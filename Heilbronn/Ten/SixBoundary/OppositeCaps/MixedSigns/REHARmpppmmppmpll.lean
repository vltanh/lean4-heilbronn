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

/-! The scalar contradiction of the HA/RE route Rmpppmmppmpll. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppmpll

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

def splitBox : Box := [((12441/100000),(227591/500000)), ((126249/1000000),(152913/500000)), ((640489/1000000),(873751/1000000)), ((516421/1000000),(861047/1000000)), ((516421/1000000),(873751/1000000)), ((620309/1000000),(861047/1000000)), ((144489/1000000),(421169/1000000)), ((138071/500000),(306111/500000)), ((62177/125000),(780751/1000000)), ((58901/200000),(972471/2000000)), ((807867/1000000),1), ((12441/100000),(90617/250000)), ((204489/1000000),(133097/250000)), ((831771/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((6330316299/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((6764423707/80000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2611403593/12500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-20331073799/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((18248060923/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-49196518539/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-17920355113/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((2112619407/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-11413451983/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1300863659/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-43435636263/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((81710096233/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((10399972479/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (160925419203/250000000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨148, false, (736637/1000000)⟩, ⟨139, false, (662000458833/1000000000000)⟩, ⟨359, false, (334631/500000)⟩, ⟨135, false, (873751/1000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨125, false, (31793444699/40000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨78, false, (723651/2000000)⟩, ⟨58, false, (87559/100000)⟩, ⟨49, false, (795428062621/1000000000000)⟩, ⟨48, false, (736637/1000000)⟩, ⟨14, false, (736637/1000000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨27, false, (364880769373/1000000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨24, false, (57930606949/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (13980526421/125000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (133415155201/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨345, true, (126249/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (349468363329/1000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (5891499617/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (278362978173/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (334663/1000000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (375488733379/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,8) true (736637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((736637/1000000))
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
    cap_seed hs (2,8,9) true (270005363/312500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((270005363/312500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (250453265207/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((250453265207/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (31793444699/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((31793444699/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (5208413881/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((5208413881/6250000000))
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
    cap_seed hs (2,3,1) true (321817177297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((321817177297/500000000000))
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
    cap_seed hs (0,5,8) false (87559/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87559/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (795428062621/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((795428062621/1000000000000))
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
    cap_seed hs (0,2,9) true (102238236071/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((102238236071/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (364880769373/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((364880769373/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (11286704747/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((11286704747/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (57930606949/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((57930606949/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (516205498799/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-516205498799/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (349468363329/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-349468363329/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (5891499617/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-5891499617/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,9) true (278362978173/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-278362978173/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (334663/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-334663/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (172827001123/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-172827001123/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 4 6 9
def clause : Clause := [[(-1,[246, 59]), (1,[469, 25]), (-1,[269, 45]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (-1,[247, 39]), (-1,[47, 239]), (1,[27, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 0 3 5 7
def clause : Clause := [[(-1,[35, 178]), (-1,[357, 18]), (-1,[57, 138]), (1,[37, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [[(-1,[239, 159]), (1,[259, 139]), (-1,[129, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (1,[456, 29]), (-1,[56, 249]), (-1,[46, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 9 0 5 6 7
def clause : Clause := [[(-1,[56, 279]), (1,[567, 29]), (-1,[67, 259]), (-1,[57, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,0,4,1,7⟩
def clause : Clause := [[(-1,[24, 127]), (-1,[12, 247]), (1,[27, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C94

namespace C95
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    signed_clause hs C94.terms (by
      have h := p.upper_area.2
      norm_num [C94.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C102.terms (by
      have h := p.upper_area.1
      norm_num [C102.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 77, 41], ⟨45, true, (74461/250000)⟩⟩, ⟨.polynomial 1, [91, 75, 87, 85, 29], ⟨39, true, (35843/100000)⟩⟩, ⟨.polynomial 2, [92, 68, 88, 84, 23], ⟨28, true, (54427/500000)⟩⟩, ⟨.polynomial 3, [88, 80, 87, 83, 23], ⟨36, true, (147757/1000000)⟩⟩, ⟨.polynomial 4, [88, 74, 87, 78, 25], ⟨15, true, (54427/500000)⟩⟩, ⟨.polynomial 5, [85, 80, 83, 82, 25], ⟨68, true, (67213/500000)⟩⟩, ⟨.polynomial 6, [87, 64, 85, 66, 35], ⟨147, true, (78101/500000)⟩⟩, ⟨.polynomial 7, [91, 42, 2, 52, 12], ⟨59, true, (54313/500000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (54313/500000)⟩, ⟨147, true, (78101/500000)⟩, ⟨68, true, (67213/500000)⟩, ⟨15, true, (54427/500000)⟩, ⟨36, true, (147757/1000000)⟩, ⟨28, true, (54427/500000)⟩, ⟨39, true, (35843/100000)⟩, ⟨45, true, (74461/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [83, 47, 0, 48, 28], ⟨589, true, (13861/125000)⟩⟩, ⟨.polynomial 9, [69, 53, 64, 59, 22], ⟨146, true, (176791/1000000)⟩⟩, ⟨.polynomial 10, [73, 45, 63, 57, 20], ⟨139, true, (219967/1000000)⟩⟩, ⟨.polynomial 11, [90, 67, 87, 69, 38], ⟨457, true, (47407/500000)⟩⟩, ⟨.polynomial 12, [88, 55, 79, 58, 34], ⟨579, true, (62783/500000)⟩⟩, ⟨.polynomial 13, [85, 43, 80, 46, 28], ⟨179, true, (71711/500000)⟩⟩, ⟨.polynomial 14, [83, 44, 81, 45, 29], ⟨679, true, (19123/200000)⟩⟩, ⟨.polynomial 15, [12, 57, 81, 77, 23], ⟨38, true, (109849/1000000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (109849/1000000)⟩, ⟨679, true, (19123/200000)⟩, ⟨179, true, (71711/500000)⟩, ⟨579, true, (62783/500000)⟩, ⟨457, true, (47407/500000)⟩, ⟨139, true, (219967/1000000)⟩, ⟨146, true, (176791/1000000)⟩, ⟨589, true, (13861/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 56, 91, 64, 34], ⟨358, true, (20297/200000)⟩⟩, ⟨.polynomial 17, [88, 47, 83, 50, 17], ⟨78, true, (5623/40000)⟩⟩, ⟨.polynomial 18, [80, 50, 72, 60, 26], ⟨138, true, (142877/1000000)⟩⟩, ⟨.polynomial 19, [89, 10, 85, 54, 19], ⟨59, true, (116287/1000000)⟩⟩, ⟨.polynomial 20, [83, 100, 64, 109, 75, 105, 39], ⟨236, true, (29463/250000)⟩⟩, ⟨.polynomial 21, [80, 1, 73, 20, 78, 98, 49], ⟨469, true, (168711/1000000)⟩⟩, ⟨.polynomial 22, [8, 87, 65, 82, 11, 80, 33], ⟨137, true, (131741/1000000)⟩⟩, ⟨.polynomial 23, [70, 75, 58, 2, 68, 78, 26], ⟨256, true, (130721/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (130721/1000000)⟩, ⟨137, true, (131741/1000000)⟩, ⟨469, true, (168711/1000000)⟩, ⟨236, true, (29463/250000)⟩, ⟨59, true, (116287/1000000)⟩, ⟨138, true, (142877/1000000)⟩, ⟨78, true, (5623/40000)⟩, ⟨358, true, (20297/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [23, 68, 101, 74, 104, 71, 47], ⟨456, true, (98329/500000)⟩⟩, ⟨.polynomial 25, [102, 2, 94, 72, 101, 69, 48], ⟨567, true, (136457/1000000)⟩⟩, ⟨.polynomial 26, [115, 69, 84, 24, 105, 87, 32], ⟨27, true, (115887/1000000)⟩⟩, ⟨.polynomial 27, [11, 61, 69, 100, 93, 71, 48], ⟨168, true, (15143/125000)⟩⟩, ⟨.polynomial 28, [12, 14, 70, 100, 26, 61, 42], ⟨137, true, (36241/250000)⟩⟩, ⟨.polynomial 29, [113, 62, 75, 100, 105, 10, 30], ⟨37, true, (160337/1000000)⟩⟩, ⟨.polynomial 30, [89, 63, 68, 84, 88, 2, 32], ⟨267, true, (47319/500000)⟩⟩, ⟨.polynomial 31, [118, 108, 7], ⟨25, true, (316721/1000000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (316721/1000000)⟩, ⟨267, true, (47319/500000)⟩, ⟨37, true, (160337/1000000)⟩, ⟨137, true, (36241/250000)⟩, ⟨168, true, (15143/125000)⟩, ⟨27, true, (115887/1000000)⟩, ⟨567, true, (136457/1000000)⟩, ⟨456, true, (98329/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨25, true, (316721/1000000)⟩, ⟨267, true, (47319/500000)⟩, ⟨37, true, (160337/1000000)⟩, ⟨137, true, (36241/250000)⟩, ⟨168, true, (15143/125000)⟩, ⟨27, true, (115887/1000000)⟩, ⟨567, true, (136457/1000000)⟩, ⟨456, true, (98329/500000)⟩, ⟨256, true, (130721/1000000)⟩, ⟨469, true, (168711/1000000)⟩, ⟨236, true, (29463/250000)⟩, ⟨59, true, (116287/1000000)⟩, ⟨78, true, (5623/40000)⟩, ⟨358, true, (20297/200000)⟩, ⟨38, true, (109849/1000000)⟩, ⟨679, true, (19123/200000)⟩, ⟨179, true, (71711/500000)⟩, ⟨579, true, (62783/500000)⟩, ⟨457, true, (47407/500000)⟩, ⟨146, true, (176791/1000000)⟩, ⟨147, true, (78101/500000)⟩, ⟨68, true, (67213/500000)⟩, ⟨36, true, (147757/1000000)⟩, ⟨189, false, (160925419203/250000000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨139, false, (662000458833/1000000000000)⟩, ⟨359, false, (334631/500000)⟩, ⟨135, false, (873751/1000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨49, false, (795428062621/1000000000000)⟩, ⟨48, false, (736637/1000000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨24, false, (57930606949/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨345, true, (126249/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (5891499617/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (278362978173/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (334663/1000000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 28, 32, 33, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 100, 101, 102, 105, 107, 109, 111, 112, 116, 118, 119, 120, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [22, 79, 58], ⟨13, true, (333757/1000000)⟩⟩, ⟨.polynomial 33, [84, 82, 8], ⟨45, true, (191329/500000)⟩⟩, ⟨.polynomial 34, [85, 81, 21], ⟨14, true, (362791/1000000)⟩⟩, ⟨.polynomial 35, [86, 79, 12], ⟨49, true, (354711/1000000)⟩⟩, ⟨.polynomial 36, [85, 81, 10], ⟨57, true, (322457/1000000)⟩⟩, ⟨.polynomial 37, [84, 26, 9], ⟨18, true, (34857/100000)⟩⟩, ⟨.polynomial 38, [83, 82, 21], ⟨79, true, (56323/200000)⟩⟩, ⟨.polynomial 39, [17, 73, 65], ⟨123, true, (75963/250000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (75963/250000)⟩, ⟨79, true, (56323/200000)⟩, ⟨18, true, (34857/100000)⟩, ⟨57, true, (322457/1000000)⟩, ⟨49, true, (354711/1000000)⟩, ⟨14, true, (362791/1000000)⟩, ⟨45, true, (191329/500000)⟩, ⟨13, true, (333757/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [77, 75, 26], ⟨245, true, (140407/500000)⟩⟩, ⟨.polynomial 41, [42, 78, 29], ⟨127, false, (122369/200000)⟩⟩, ⟨.polynomial 42, [79, 11, 63], ⟨246, true, (140319/500000)⟩⟩, ⟨.polynomial 43, [70, 68, 28], ⟨359, true, (155783/500000)⟩⟩, ⟨.polynomial 44, [61, 28, 60], ⟨189, true, (164711/500000)⟩⟩, ⟨.polynomial 45, [6, 58], ⟨279, true, (169037/1000000)⟩⟩, ⟨.polynomial 46, [6, 4], ⟨237, true, (122121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [62, 84, 97, 20, 61, 54], ⟨57, false, (273807/500000)⟩⟩]
def state5 : List Endpoint := [⟨57, false, (273807/500000)⟩, ⟨237, true, (122121/1000000)⟩, ⟨279, true, (169037/1000000)⟩, ⟨189, true, (164711/500000)⟩, ⟨359, true, (155783/500000)⟩, ⟨246, true, (140319/500000)⟩, ⟨127, false, (122369/200000)⟩, ⟨245, true, (140407/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 0,9, false⟩, [63, 85, 98, 21, 61, 53], ⟨79, false, (605689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [64, 86, 99, 22, 31, 89, 77], ⟨378, true, (11963/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [65, 87, 100, 23, 15, 88], ⟨147, true, (169653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [66, 88, 101, 24, 15, 87], ⟨479, true, (4699/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 28, 101, 106, 98, 85, 70], ⟨169, true, (123651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 85, 97, 107, 105, 94, 9], ⟨356, true, (403787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 86, 98, 108, 24, 7, 79], ⟨367, true, (22987/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [68, 87, 99, 109, 37, 95, 79], ⟨368, true, (139129/1000000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (139129/1000000)⟩, ⟨367, true, (22987/200000)⟩, ⟨356, true, (403787/1000000)⟩, ⟨169, true, (123651/1000000)⟩, ⟨479, true, (4699/40000)⟩, ⟨147, true, (169653/1000000)⟩, ⟨378, true, (11963/125000)⟩, ⟨79, false, (605689/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [69, 88, 100, 110, 22, 15, 78], ⟨456, true, (201581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [70, 89, 101, 111, 20, 92, 42], ⟨567, true, (76293/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [69, 85, 21, 28, 106, 39], ⟨578, true, (2783/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 85, 106, 49, 39, 9, 76], ⟨678, true, (12533/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 86, 107, 50, 21, 85, 44], ⟨679, true, (32957/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [71, 87, 108, 51, 104, 85, 16], ⟨689, true, (350539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [69, 5, 111, 113, 73, 93], ⟨356, false, (3843/6250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [70, 6, 112, 114, 67, 86], ⟨568, false, (155201/250000)⟩⟩]
def state7 : List Endpoint := [⟨568, false, (155201/250000)⟩, ⟨356, false, (3843/6250)⟩, ⟨689, true, (350539/1000000)⟩, ⟨679, true, (32957/250000)⟩, ⟨678, true, (12533/125000)⟩, ⟨578, true, (2783/25000)⟩, ⟨567, true, (76293/500000)⟩, ⟨456, true, (201581/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [16, 6, 109, 113, 112, 44], ⟨68, true, (141733/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [17, 7, 110, 114, 121, 106, 18], ⟨236, true, (69493/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 7, 46, 29, 112, 84, 21], ⟨179, true, (45017/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [70, 5, 111, 2, 33, 90, 89], ⟨456, true, (208963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 16, 22, 105, 108, 96, 92], ⟨378, true, (113757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 18, 40, 98, 25, 91, 87], ⟨579, true, (2126/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [66, 18, 95, 99, 4, 27, 102], ⟨267, true, (62047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 19, 96, 100, 97, 58, 18], ⟨167, true, (107481/1000000)⟩⟩]
def state8 : List Endpoint := [⟨167, true, (107481/1000000)⟩, ⟨267, true, (62047/500000)⟩, ⟨579, true, (2126/15625)⟩, ⟨378, true, (113757/1000000)⟩, ⟨456, true, (208963/1000000)⟩, ⟨179, true, (45017/250000)⟩, ⟨236, true, (69493/500000)⟩, ⟨68, true, (141733/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨167, true, (107481/1000000)⟩, ⟨267, true, (62047/500000)⟩, ⟨579, true, (2126/15625)⟩, ⟨378, true, (113757/1000000)⟩, ⟨456, true, (208963/1000000)⟩, ⟨179, true, (45017/250000)⟩, ⟨236, true, (69493/500000)⟩, ⟨68, true, (141733/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨356, false, (3843/6250)⟩, ⟨679, true, (32957/250000)⟩, ⟨678, true, (12533/125000)⟩, ⟨578, true, (2783/25000)⟩, ⟨567, true, (76293/500000)⟩, ⟨368, true, (139129/1000000)⟩, ⟨367, true, (22987/200000)⟩, ⟨356, true, (403787/1000000)⟩, ⟨169, true, (123651/1000000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨57, false, (273807/500000)⟩, ⟨279, true, (169037/1000000)⟩, ⟨123, true, (75963/250000)⟩, ⟨18, true, (34857/100000)⟩, ⟨13, true, (333757/1000000)⟩, ⟨25, true, (316721/1000000)⟩, ⟨168, true, (15143/125000)⟩, ⟨59, true, (116287/1000000)⟩, ⟨38, true, (109849/1000000)⟩, ⟨36, true, (147757/1000000)⟩, ⟨189, false, (160925419203/250000000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨139, false, (662000458833/1000000000000)⟩, ⟨359, false, (334631/500000)⟩, ⟨135, false, (873751/1000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨48, false, (736637/1000000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨345, true, (126249/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (278362978173/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 23, 24, 26, 32, 34, 39, 40, 44, 51, 54, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 13, 15, 62, 63, 59, 56], ⟨478, true, (30283/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [33, 3, 61, 63, 87, 25, 84], ⟨27, true, (74967/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [32, 55, 14, 57, 18, 63, 16], ⟨367, true, (35799/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 14, 15, 16, 85, 31, 30], ⟨37, true, (21099/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [33, 56, 9, 57, 26, 78], ⟨78, true, (150627/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [34, 57, 10, 58, 26, 77, 76], ⟨237, true, (150243/1000000)⟩⟩, ⟨.polynomial 47, [80, 56], ⟨289, true, (237037/500000)⟩⟩, ⟨.polynomial 48, [77, 44], ⟨249, true, (424623/1000000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (424623/1000000)⟩, ⟨289, true, (237037/500000)⟩, ⟨237, true, (150243/1000000)⟩, ⟨78, true, (150627/1000000)⟩, ⟨37, true, (21099/100000)⟩, ⟨367, true, (35799/250000)⟩, ⟨27, true, (74967/500000)⟩, ⟨478, true, (30283/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [84, 5], ⟨35, true, (371523/500000)⟩⟩, ⟨.polynomial 50, [85, 20], ⟨58, true, (350057/500000)⟩⟩, ⟨.polynomial 51, [86, 21], ⟨89, true, (350057/500000)⟩⟩, ⟨.polynomial 52, [68, 11], ⟨124, true, (707331/1000000)⟩⟩, ⟨.polynomial 53, [10, 92, 81], ⟨24, true, (167967/500000)⟩⟩, ⟨.polynomial 0, [94, 92, 17], ⟨45, true, (394963/1000000)⟩⟩, ⟨.polynomial 54, [94, 9, 13], ⟨48, true, (364759/1000000)⟩⟩, ⟨.polynomial 55, [94, 91, 28], ⟨57, true, (169293/500000)⟩⟩]
def state10 : List Endpoint := [⟨57, true, (169293/500000)⟩, ⟨48, true, (364759/1000000)⟩, ⟨45, true, (394963/1000000)⟩, ⟨24, true, (167967/500000)⟩, ⟨124, true, (707331/1000000)⟩, ⟨89, true, (350057/500000)⟩, ⟨58, true, (350057/500000)⟩, ⟨35, true, (371523/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [94, 23, 41], ⟨18, true, (355877/1000000)⟩⟩, ⟨.polynomial 57, [93, 92, 27], ⟨79, true, (79457/250000)⟩⟩, ⟨.polynomial 58, [12, 86, 80], ⟨235, true, (336243/1000000)⟩⟩, ⟨.polynomial 59, [25, 86, 80], ⟨123, true, (162493/500000)⟩⟩, ⟨.polynomial 60, [89, 21, 77], ⟨246, true, (155047/500000)⟩⟩, ⟨.polynomial 61, [88, 87, 38], ⟨129, true, (309651/1000000)⟩⟩, ⟨.polynomial 62, [84, 82, 24], ⟨359, true, (20129/62500)⟩⟩, ⟨.polynomial 63, [26, 83, 75], ⟨389, true, (299757/1000000)⟩⟩]
def state11 : List Endpoint := [⟨389, true, (299757/1000000)⟩, ⟨359, true, (20129/62500)⟩, ⟨129, true, (309651/1000000)⟩, ⟨246, true, (155047/500000)⟩, ⟨123, true, (162493/500000)⟩, ⟨235, true, (336243/1000000)⟩, ⟨79, true, (79457/250000)⟩, ⟨18, true, (355877/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [81, 23, 35], ⟨468, true, (78599/250000)⟩⟩, ⟨.polynomial 65, [78, 30, 77], ⟨189, true, (91517/250000)⟩⟩, ⟨.polynomial 2, [112, 15, 109, 53, 71], ⟨28, true, (115193/1000000)⟩⟩, ⟨.polynomial 4, [18, 104, 50, 53, 72], ⟨15, true, (129817/1000000)⟩⟩, ⟨.polynomial 66, [19, 104, 24, 107, 47], ⟨36, true, (162021/1000000)⟩⟩, ⟨.polynomial 5, [110, 19, 14, 108, 73], ⟨68, true, (147119/1000000)⟩⟩, ⟨.polynomial 67, [109, 19, 56, 0, 72], ⟨69, true, (939/10000)⟩⟩, ⟨.polynomial 7, [22, 85, 3, 8, 64], ⟨59, true, (63469/500000)⟩⟩]
def state12 : List Endpoint := [⟨59, true, (63469/500000)⟩, ⟨69, true, (939/10000)⟩, ⟨68, true, (147119/1000000)⟩, ⟨36, true, (162021/1000000)⟩, ⟨15, true, (129817/1000000)⟩, ⟨28, true, (115193/1000000)⟩, ⟨189, true, (91517/250000)⟩, ⟨468, true, (78599/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 9, [20, 93, 99, 96, 72], ⟨146, true, (178717/1000000)⟩⟩, ⟨.polynomial 68, [17, 36, 28, 95, 79], ⟨578, true, (127093/1000000)⟩⟩, ⟨.polynomial 12, [18, 94, 16, 96, 80], ⟨579, true, (2308/15625)⟩⟩, ⟨.polynomial 15, [8, 11, 24, 107, 71], ⟨38, true, (57661/500000)⟩⟩, ⟨.polynomial 16, [0, 95, 26, 99, 79], ⟨358, true, (25737/250000)⟩⟩, ⟨.polynomial 69, [1, 11, 20, 13, 78], ⟨138, true, (170047/1000000)⟩⟩, ⟨.polynomial 70, [109, 92, 16, 15, 69], ⟨259, true, (759/4000)⟩⟩, ⟨.polynomial 71, [30, 105, 16, 123, 7, 45, 84], ⟨256, true, (70191/500000)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (70191/500000)⟩, ⟨259, true, (759/4000)⟩, ⟨138, true, (170047/1000000)⟩, ⟨358, true, (25737/250000)⟩, ⟨38, true, (57661/500000)⟩, ⟨579, true, (2308/15625)⟩, ⟨578, true, (127093/1000000)⟩, ⟨146, true, (178717/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [26, 106, 119, 32, 121, 1, 90], ⟨456, true, (229533/1000000)⟩⟩, ⟨.polynomial 73, [120, 61, 117, 2, 25, 107, 91], ⟨567, true, (158589/1000000)⟩⟩, ⟨.polynomial 74, [118, 5, 53, 33, 12, 104, 51], ⟨78, true, (31797/200000)⟩⟩, ⟨.polynomial 75, [29, 46, 102, 39, 28, 105, 85], ⟨347, true, (56233/500000)⟩⟩, ⟨.polynomial 76, [35, 61, 21, 122, 12, 105, 89], ⟨156, true, (80379/500000)⟩⟩, ⟨.polynomial 27, [9, 62, 21, 123, 34, 106, 90], ⟨168, true, (64507/500000)⟩⟩, ⟨.polynomial 77, [37, 57, 108, 16, 30, 60, 54], ⟨37, true, (217927/1000000)⟩⟩, ⟨.polynomial 78, [120, 100, 35, 50, 27, 46, 82], ⟨278, true, (78917/500000)⟩⟩]
def state14 : List Endpoint := [⟨278, true, (78917/500000)⟩, ⟨37, true, (217927/1000000)⟩, ⟨168, true, (64507/500000)⟩, ⟨156, true, (80379/500000)⟩, ⟨347, true, (56233/500000)⟩, ⟨78, true, (31797/200000)⟩, ⟨567, true, (158589/1000000)⟩, ⟨456, true, (229533/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨278, true, (78917/500000)⟩, ⟨37, true, (217927/1000000)⟩, ⟨168, true, (64507/500000)⟩, ⟨156, true, (80379/500000)⟩, ⟨347, true, (56233/500000)⟩, ⟨78, true, (31797/200000)⟩, ⟨567, true, (158589/1000000)⟩, ⟨456, true, (229533/1000000)⟩, ⟨256, true, (70191/500000)⟩, ⟨138, true, (170047/1000000)⟩, ⟨38, true, (57661/500000)⟩, ⟨579, true, (2308/15625)⟩, ⟨578, true, (127093/1000000)⟩, ⟨146, true, (178717/1000000)⟩, ⟨59, true, (63469/500000)⟩, ⟨69, true, (939/10000)⟩, ⟨36, true, (162021/1000000)⟩, ⟨28, true, (115193/1000000)⟩, ⟨189, true, (91517/250000)⟩, ⟨468, true, (78599/250000)⟩, ⟨389, true, (299757/1000000)⟩, ⟨129, true, (309651/1000000)⟩, ⟨246, true, (155047/500000)⟩, ⟨123, true, (162493/500000)⟩, ⟨235, true, (336243/1000000)⟩, ⟨79, true, (79457/250000)⟩, ⟨48, true, (364759/1000000)⟩, ⟨45, true, (394963/1000000)⟩, ⟨24, true, (167967/500000)⟩, ⟨124, true, (707331/1000000)⟩, ⟨89, true, (350057/500000)⟩, ⟨58, true, (350057/500000)⟩, ⟨35, true, (371523/500000)⟩, ⟨289, true, (237037/500000)⟩, ⟨237, true, (150243/1000000)⟩, ⟨367, true, (35799/250000)⟩, ⟨478, true, (30283/250000)⟩, ⟨378, true, (113757/1000000)⟩, ⟨179, true, (45017/250000)⟩, ⟨568, false, (155201/250000)⟩, ⟨356, false, (3843/6250)⟩, ⟨679, true, (32957/250000)⟩, ⟨678, true, (12533/125000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨57, false, (273807/500000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨139, false, (662000458833/1000000000000)⟩, ⟨135, false, (873751/1000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨345, true, (126249/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (278362978173/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 41, 42, 45, 47, 51, 53, 56, 57, 58, 59, 66, 67, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 124, 125, 126, 127, 128, 129, 132, 133, 134] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [27, 65, 71, 25, 26, 11, 56], ⟨479, true, (137243/1000000)⟩⟩, ⟨.polynomial 31, [92, 89, 9], ⟨25, true, (163191/500000)⟩⟩, ⟨.polynomial 80, [93, 17, 80], ⟨29, true, (2799/10000)⟩⟩, ⟨.polynomial 32, [19, 90, 76], ⟨13, true, (348021/1000000)⟩⟩, ⟨.polynomial 33, [94, 92, 11], ⟨45, true, (415533/1000000)⟩⟩, ⟨.polynomial 81, [94, 10, 41], ⟨48, true, (373117/1000000)⟩⟩, ⟨.polynomial 36, [94, 91, 12], ⟨57, true, (344589/1000000)⟩⟩, ⟨.polynomial 38, [92, 22, 48], ⟨79, true, (39841/125000)⟩⟩]
def state15 : List Endpoint := [⟨79, true, (39841/125000)⟩, ⟨57, true, (344589/1000000)⟩, ⟨48, true, (373117/1000000)⟩, ⟨45, true, (415533/1000000)⟩, ⟨13, true, (348021/1000000)⟩, ⟨29, true, (2799/10000)⟩, ⟨25, true, (163191/500000)⟩, ⟨479, true, (137243/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [16, 87, 11], ⟨125, true, (19707/50000)⟩⟩, ⟨.polynomial 43, [83, 81, 20], ⟨359, true, (20857/62500)⟩⟩, ⟨.polynomial 83, [16, 22, 52], ⟨568, true, (192973/500000)⟩⟩, ⟨.polynomial 45, [3, 74], ⟨279, true, (191313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [76, 20, 100, 103, 98, 33, 79], ⟨169, true, (128703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 91, 28, 104, 45, 37, 3], ⟨356, true, (427379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [77, 92, 29, 105, 7, 94, 25], ⟨567, true, (32531/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [76, 89, 8, 16, 11, 62], ⟨137, false, (4989/12500)⟩⟩]
def state16 : List Endpoint := [⟨137, false, (4989/12500)⟩, ⟨567, true, (32531/200000)⟩, ⟨356, true, (427379/1000000)⟩, ⟨169, true, (128703/1000000)⟩, ⟨279, true, (191313/1000000)⟩, ⟨568, true, (192973/500000)⟩, ⟨359, true, (20857/62500)⟩, ⟨125, true, (19707/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 89, 103, 32, 21, 53, 82], ⟨678, true, (105533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [77, 90, 104, 33, 9, 89, 55], ⟨679, true, (147533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 91, 105, 34, 48, 38, 36], ⟨689, true, (374297/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [76, 26, 107, 109, 13, 50], ⟨68, true, (74137/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [64, 5, 105, 108, 52, 21], ⟨36, true, (163199/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [65, 6, 106, 109, 114, 45, 55], ⟨236, true, (14403/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [66, 7, 107, 110, 80, 12, 94], ⟨369, false, (238233/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [79, 12, 3, 111, 37, 53], ⟨69, true, (95857/1000000)⟩⟩]
def state17 : List Endpoint := [⟨69, true, (95857/1000000)⟩, ⟨369, false, (238233/500000)⟩, ⟨236, true, (14403/100000)⟩, ⟨36, true, (163199/1000000)⟩, ⟨68, true, (74137/500000)⟩, ⟨689, true, (374297/1000000)⟩, ⟨679, true, (147533/1000000)⟩, ⟨678, true, (105533/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 36, 29, 17, 110, 91, 42], ⟨179, true, (100233/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,8, false⟩, [68, 7, 1, 110, 42, 25, 58], ⟨268, true, (35409/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [81, 7, 2, 6, 21, 97, 96], ⟨456, true, (57719/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 26, 15, 108, 110, 102, 47], ⟨378, true, (116073/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [79, 15, 106, 107, 111, 37, 48], ⟨368, true, (36423/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [77, 28, 101, 33, 122, 57, 26], ⟨27, true, (76171/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [78, 29, 102, 34, 53, 59, 51], ⟨127, true, (181419/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [79, 30, 103, 35, 9, 53, 109], ⟨267, true, (130001/1000000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (130001/1000000)⟩, ⟨127, true, (181419/500000)⟩, ⟨27, true, (76171/500000)⟩, ⟨368, true, (36423/250000)⟩, ⟨378, true, (116073/1000000)⟩, ⟨456, true, (57719/250000)⟩, ⟨268, true, (35409/200000)⟩, ⟨179, true, (100233/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨267, true, (130001/1000000)⟩, ⟨127, true, (181419/500000)⟩, ⟨27, true, (76171/500000)⟩, ⟨368, true, (36423/250000)⟩, ⟨378, true, (116073/1000000)⟩, ⟨456, true, (57719/250000)⟩, ⟨268, true, (35409/200000)⟩, ⟨179, true, (100233/500000)⟩, ⟨69, true, (95857/1000000)⟩, ⟨369, false, (238233/500000)⟩, ⟨236, true, (14403/100000)⟩, ⟨36, true, (163199/1000000)⟩, ⟨679, true, (147533/1000000)⟩, ⟨678, true, (105533/1000000)⟩, ⟨137, false, (4989/12500)⟩, ⟨567, true, (32531/200000)⟩, ⟨356, true, (427379/1000000)⟩, ⟨169, true, (128703/1000000)⟩, ⟨279, true, (191313/1000000)⟩, ⟨359, true, (20857/62500)⟩, ⟨125, true, (19707/50000)⟩, ⟨25, true, (163191/500000)⟩, ⟨479, true, (137243/1000000)⟩, ⟨168, true, (64507/500000)⟩, ⟨347, true, (56233/500000)⟩, ⟨78, true, (31797/200000)⟩, ⟨38, true, (57661/500000)⟩, ⟨578, true, (127093/1000000)⟩, ⟨146, true, (178717/1000000)⟩, ⟨59, true, (63469/500000)⟩, ⟨468, true, (78599/250000)⟩, ⟨123, true, (162493/500000)⟩, ⟨235, true, (336243/1000000)⟩, ⟨124, true, (707331/1000000)⟩, ⟨89, true, (350057/500000)⟩, ⟨35, true, (371523/500000)⟩, ⟨367, true, (35799/250000)⟩, ⟨568, false, (155201/250000)⟩, ⟨356, false, (3843/6250)⟩, ⟨79, false, (605689/1000000)⟩, ⟨57, false, (273807/500000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨139, false, (662000458833/1000000000000)⟩, ⟨135, false, (873751/1000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨345, true, (126249/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (278362978173/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 22, 23, 30, 31, 34, 36, 37, 42, 44, 45, 46, 51, 55, 56, 61, 62, 64, 67, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 22, 67, 24, 68, 28, 17], ⟨167, true, (10931/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [39, 16, 37, 70, 71, 67, 31], ⟨478, true, (25297/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [43, 64, 29, 66, 34, 33, 80], ⟨237, true, (157091/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [44, 65, 30, 67, 19, 71, 6], ⟨367, true, (147979/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [41, 17, 31, 19, 39, 15, 30], ⟨37, true, (28979/125000)⟩⟩, ⟨.polynomial 47, [39, 64], ⟨289, true, (1913/4000)⟩⟩, ⟨.polynomial 48, [39, 53], ⟨249, true, (21639/50000)⟩⟩, ⟨.polynomial 49, [87, 3], ⟨35, true, (747829/1000000)⟩⟩]
def state19 : List Endpoint := [⟨35, true, (747829/1000000)⟩, ⟨249, true, (21639/50000)⟩, ⟨289, true, (1913/4000)⟩, ⟨37, true, (28979/125000)⟩, ⟨367, true, (147979/1000000)⟩, ⟨237, true, (157091/1000000)⟩, ⟨478, true, (25297/200000)⟩, ⟨167, true, (10931/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [88, 21], ⟨58, true, (705383/1000000)⟩⟩, ⟨.polynomial 51, [89, 22], ⟨89, true, (705383/1000000)⟩⟩, ⟨.polynomial 52, [75, 9], ⟨124, true, (17729/25000)⟩⟩, ⟨.polynomial 53, [13, 95, 87], ⟨24, true, (169171/500000)⟩⟩, ⟨.polynomial 84, [23, 94, 80], ⟨13, true, (349199/1000000)⟩⟩, ⟨.polynomial 0, [98, 96, 18], ⟨45, true, (104219/250000)⟩⟩, ⟨.polynomial 54, [98, 39, 12], ⟨48, true, (37847/100000)⟩⟩, ⟨.polynomial 55, [98, 95, 30], ⟨57, true, (69731/200000)⟩⟩]
def state20 : List Endpoint := [⟨57, true, (69731/200000)⟩, ⟨48, true, (37847/100000)⟩, ⟨45, true, (104219/250000)⟩, ⟨13, true, (349199/1000000)⟩, ⟨24, true, (169171/500000)⟩, ⟨124, true, (17729/25000)⟩, ⟨89, true, (705383/1000000)⟩, ⟨58, true, (705383/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [96, 24, 28], ⟨79, true, (33639/100000)⟩⟩, ⟨.polynomial 58, [14, 92, 86], ⟨235, true, (343091/1000000)⟩⟩, ⟨.polynomial 59, [28, 92, 86], ⟨123, true, (33003/100000)⟩⟩, ⟨.polynomial 60, [95, 19, 84], ⟨246, true, (316001/1000000)⟩⟩, ⟨.polynomial 85, [94, 26, 43], ⟨128, true, (399059/1000000)⟩⟩, ⟨.polynomial 61, [95, 94, 38], ⟨129, true, (314703/1000000)⟩⟩, ⟨.polynomial 63, [26, 89, 83], ⟨389, true, (302073/1000000)⟩⟩, ⟨.polynomial 64, [88, 21, 36], ⟨468, true, (162509/500000)⟩⟩]
def state21 : List Endpoint := [⟨468, true, (162509/500000)⟩, ⟨389, true, (302073/1000000)⟩, ⟨129, true, (314703/1000000)⟩, ⟨128, true, (399059/1000000)⟩, ⟨246, true, (316001/1000000)⟩, ⟨123, true, (33003/100000)⟩, ⟨235, true, (343091/1000000)⟩, ⟨79, true, (33639/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [86, 31, 85], ⟨189, true, (193233/500000)⟩⟩, ⟨.polynomial 86, [113, 16, 46, 51, 82], ⟨28, true, (29539/250000)⟩⟩, ⟨.polynomial 4, [18, 107, 13, 55, 80], ⟨15, true, (68493/500000)⟩⟩, ⟨.polynomial 66, [19, 107, 22, 110, 67], ⟨36, true, (166373/1000000)⟩⟩, ⟨.polynomial 5, [113, 19, 13, 111, 81], ⟨68, true, (149741/1000000)⟩⟩, ⟨.polynomial 67, [112, 19, 58, 0, 81], ⟨69, true, (9663/100000)⟩⟩, ⟨.polynomial 87, [18, 31, 117, 106, 79], ⟨27, true, (152619/1000000)⟩⟩, ⟨.polynomial 88, [23, 101, 57, 103, 89], ⟨358, true, (103861/1000000)⟩⟩]
def state22 : List Endpoint := [⟨358, true, (103861/1000000)⟩, ⟨27, true, (152619/1000000)⟩, ⟨69, true, (9663/100000)⟩, ⟨68, true, (149741/1000000)⟩, ⟨36, true, (166373/1000000)⟩, ⟨15, true, (68493/500000)⟩, ⟨28, true, (29539/250000)⟩, ⟨189, true, (193233/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 89, [24, 98, 18, 0, 84], ⟨345, true, (128879/1000000)⟩⟩, ⟨.polynomial 7, [25, 96, 6, 52, 76], ⟨59, true, (32979/250000)⟩⟩, ⟨.polynomial 9, [23, 102, 108, 105, 84], ⟨146, true, (178981/1000000)⟩⟩, ⟨.polynomial 68, [19, 39, 60, 104, 90], ⟨578, true, (133699/1000000)⟩⟩, ⟨.polynomial 12, [20, 103, 19, 105, 91], ⟨579, true, (30831/200000)⟩⟩, ⟨.polynomial 15, [11, 14, 27, 115, 83], ⟨38, true, (58617/500000)⟩⟩, ⟨.polynomial 18, [116, 13, 17, 15, 84], ⟨138, true, (90557/500000)⟩⟩, ⟨.polynomial 70, [116, 102, 17, 58, 81], ⟨259, true, (39549/200000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (39549/200000)⟩, ⟨138, true, (90557/500000)⟩, ⟨38, true, (58617/500000)⟩, ⟨579, true, (30831/200000)⟩, ⟨578, true, (133699/1000000)⟩, ⟨146, true, (178981/1000000)⟩, ⟨59, true, (32979/250000)⟩, ⟨345, true, (128879/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨259, true, (39549/200000)⟩, ⟨138, true, (90557/500000)⟩, ⟨38, true, (58617/500000)⟩, ⟨579, true, (30831/200000)⟩, ⟨578, true, (133699/1000000)⟩, ⟨146, true, (178981/1000000)⟩, ⟨59, true, (32979/250000)⟩, ⟨345, true, (128879/1000000)⟩, ⟨358, true, (103861/1000000)⟩, ⟨27, true, (152619/1000000)⟩, ⟨69, true, (9663/100000)⟩, ⟨68, true, (149741/1000000)⟩, ⟨36, true, (166373/1000000)⟩, ⟨28, true, (29539/250000)⟩, ⟨189, true, (193233/500000)⟩, ⟨468, true, (162509/500000)⟩, ⟨389, true, (302073/1000000)⟩, ⟨129, true, (314703/1000000)⟩, ⟨246, true, (316001/1000000)⟩, ⟨123, true, (33003/100000)⟩, ⟨235, true, (343091/1000000)⟩, ⟨79, true, (33639/100000)⟩, ⟨57, true, (69731/200000)⟩, ⟨48, true, (37847/100000)⟩, ⟨45, true, (104219/250000)⟩, ⟨124, true, (17729/25000)⟩, ⟨89, true, (705383/1000000)⟩, ⟨58, true, (705383/1000000)⟩, ⟨35, true, (747829/1000000)⟩, ⟨249, true, (21639/50000)⟩, ⟨289, true, (1913/4000)⟩, ⟨37, true, (28979/125000)⟩, ⟨367, true, (147979/1000000)⟩, ⟨237, true, (157091/1000000)⟩, ⟨478, true, (25297/200000)⟩, ⟨378, true, (116073/1000000)⟩, ⟨179, true, (100233/500000)⟩, ⟨369, false, (238233/500000)⟩, ⟨236, true, (14403/100000)⟩, ⟨679, true, (147533/1000000)⟩, ⟨678, true, (105533/1000000)⟩, ⟨137, false, (4989/12500)⟩, ⟨356, true, (427379/1000000)⟩, ⟨169, true, (128703/1000000)⟩, ⟨279, true, (191313/1000000)⟩, ⟨359, true, (20857/62500)⟩, ⟨125, true, (19707/50000)⟩, ⟨568, false, (155201/250000)⟩, ⟨356, false, (3843/6250)⟩, ⟨79, false, (605689/1000000)⟩, ⟨57, false, (273807/500000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 44, 47, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 71, [28, 80, 45, 92, 6, 38, 62], ⟨256, true, (143853/1000000)⟩⟩, ⟨.polynomial 72, [25, 81, 90, 30, 92, 1, 68], ⟨456, true, (238189/1000000)⟩⟩, ⟨.polynomial 73, [91, 46, 88, 2, 24, 82, 69], ⟨567, true, (167763/1000000)⟩⟩, ⟨.polynomial 74, [89, 11, 43, 31, 14, 80, 51], ⟨78, true, (41677/250000)⟩⟩, ⟨.polynomial 90, [75, 16, 91, 46, 10, 80, 41], ⟨15, true, (141641/1000000)⟩⟩, ⟨.polynomial 75, [29, 40, 79, 36, 28, 82, 65], ⟨347, true, (60043/500000)⟩⟩, ⟨.polynomial 91, [52, 81, 77, 39, 23, 83, 47], ⟨259, true, (201773/1000000)⟩⟩, ⟨.polynomial 76, [35, 50, 52, 95, 13, 83, 69], ⟨156, true, (83937/500000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (83937/500000)⟩, ⟨259, true, (201773/1000000)⟩, ⟨347, true, (60043/500000)⟩, ⟨15, true, (141641/1000000)⟩, ⟨78, true, (41677/250000)⟩, ⟨567, true, (167763/1000000)⟩, ⟨456, true, (238189/1000000)⟩, ⟨256, true, (143853/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [10, 51, 24, 96, 34, 84, 70], ⟨168, true, (6543/50000)⟩⟩, ⟨.polynomial 78, [94, 79, 34, 44, 28, 43, 62], ⟨278, true, (20343/125000)⟩⟩, ⟨.polynomial 79, [34, 79, 84, 31, 33, 13, 70], ⟨479, true, (1833/12500)⟩⟩, ⟨.polynomial 92, [20, 101, 94], ⟨24, true, (338619/1000000)⟩⟩, ⟨.polynomial 31, [104, 101, 11], ⟨25, true, (329853/1000000)⟩⟩, ⟨.polynomial 80, [105, 23, 93], ⟨29, true, (28263/100000)⟩⟩, ⟨.polynomial 93, [79, 26, 103], ⟨356, false, (307189/500000)⟩⟩, ⟨.polynomial 32, [27, 103, 91], ⟨13, true, (352373/1000000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (352373/1000000)⟩, ⟨356, false, (307189/500000)⟩, ⟨29, true, (28263/100000)⟩, ⟨25, true, (329853/1000000)⟩, ⟨24, true, (338619/1000000)⟩, ⟨479, true, (1833/12500)⟩, ⟨278, true, (20343/125000)⟩, ⟨168, true, (6543/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [107, 105, 14], ⟨45, true, (424189/1000000)⟩⟩, ⟨.polynomial 81, [107, 13, 51], ⟨48, true, (386193/1000000)⟩⟩, ⟨.polynomial 36, [107, 104, 15], ⟨57, true, (353763/1000000)⟩⟩, ⟨.polynomial 38, [105, 29, 58], ⟨79, true, (337163/1000000)⟩⟩, ⟨.polynomial 82, [19, 101, 12], ⟨125, true, (404727/1000000)⟩⟩, ⟨.polynomial 43, [98, 96, 24], ⟨359, true, (68031/200000)⟩⟩, ⟨.polynomial 83, [19, 26, 62], ⟨568, true, (81399/200000)⟩⟩, ⟨.polynomial 45, [3, 90], ⟨279, true, (202379/1000000)⟩⟩]
def state26 : List Endpoint := [⟨279, true, (202379/1000000)⟩, ⟨568, true, (81399/200000)⟩, ⟨359, true, (68031/200000)⟩, ⟨125, true, (404727/1000000)⟩, ⟨79, true, (337163/1000000)⟩, ⟨57, true, (353763/1000000)⟩, ⟨48, true, (386193/1000000)⟩, ⟨45, true, (424189/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 94, [31], ⟨135, false, (871121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [93, 24, 114, 117, 112, 42, 96], ⟨169, true, (25907/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [93, 106, 36, 118, 54, 46, 4], ⟨356, true, (433557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [92, 104, 8, 58, 11, 2], ⟨137, false, (194099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [92, 104, 116, 40, 24, 63, 98], ⟨678, true, (13373/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [93, 105, 117, 41, 9, 104, 65], ⟨679, true, (78029/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [91, 28, 119, 121, 12, 57], ⟨68, true, (18851/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [81, 28, 117, 120, 125, 51, 64], ⟨236, true, (36589/250000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (36589/250000)⟩, ⟨68, true, (18851/125000)⟩, ⟨679, true, (78029/500000)⟩, ⟨678, true, (13373/125000)⟩, ⟨137, false, (194099/500000)⟩, ⟨356, true, (433557/1000000)⟩, ⟨169, true, (25907/200000)⟩, ⟨135, false, (871121/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨236, true, (36589/250000)⟩, ⟨68, true, (18851/125000)⟩, ⟨679, true, (78029/500000)⟩, ⟨678, true, (13373/125000)⟩, ⟨137, false, (194099/500000)⟩, ⟨356, true, (433557/1000000)⟩, ⟨169, true, (25907/200000)⟩, ⟨135, false, (871121/1000000)⟩, ⟨279, true, (202379/1000000)⟩, ⟨568, true, (81399/200000)⟩, ⟨359, true, (68031/200000)⟩, ⟨125, true, (404727/1000000)⟩, ⟨57, true, (353763/1000000)⟩, ⟨45, true, (424189/1000000)⟩, ⟨356, false, (307189/500000)⟩, ⟨29, true, (28263/100000)⟩, ⟨25, true, (329853/1000000)⟩, ⟨24, true, (338619/1000000)⟩, ⟨479, true, (1833/12500)⟩, ⟨278, true, (20343/125000)⟩, ⟨168, true, (6543/50000)⟩, ⟨259, true, (201773/1000000)⟩, ⟨347, true, (60043/500000)⟩, ⟨15, true, (141641/1000000)⟩, ⟨78, true, (41677/250000)⟩, ⟨567, true, (167763/1000000)⟩, ⟨138, true, (90557/500000)⟩, ⟨38, true, (58617/500000)⟩, ⟨578, true, (133699/1000000)⟩, ⟨146, true, (178981/1000000)⟩, ⟨59, true, (32979/250000)⟩, ⟨345, true, (128879/1000000)⟩, ⟨36, true, (166373/1000000)⟩, ⟨28, true, (29539/250000)⟩, ⟨189, true, (193233/500000)⟩, ⟨468, true, (162509/500000)⟩, ⟨389, true, (302073/1000000)⟩, ⟨129, true, (314703/1000000)⟩, ⟨246, true, (316001/1000000)⟩, ⟨123, true, (33003/100000)⟩, ⟨235, true, (343091/1000000)⟩, ⟨124, true, (17729/25000)⟩, ⟨89, true, (705383/1000000)⟩, ⟨35, true, (747829/1000000)⟩, ⟨289, true, (1913/4000)⟩, ⟨367, true, (147979/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨57, false, (273807/500000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 33, 34, 36, 37, 38, 39, 44, 45, 46, 47, 48, 49, 50, 51, 52, 57, 58, 60, 62, 64, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [48, 25, 84, 87, 60, 10, 73], ⟨369, false, (475371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [59, 10, 2, 88, 31, 43], ⟨69, true, (48821/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [60, 30, 26, 14, 87, 71, 36], ⟨179, true, (13223/62500)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,8, false⟩, [50, 5, 1, 87, 36, 22, 47], ⟨268, true, (90317/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 22, 12, 85, 86, 80, 40], ⟨378, true, (29083/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [58, 11, 83, 84, 87, 31, 41], ⟨368, true, (9261/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [56, 24, 79, 28, 98, 23, 21], ⟨27, true, (77533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [57, 25, 80, 29, 46, 48, 44], ⟨127, true, (367677/1000000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (367677/1000000)⟩, ⟨27, true, (77533/500000)⟩, ⟨368, true, (9261/62500)⟩, ⟨378, true, (29083/250000)⟩, ⟨268, true, (90317/500000)⟩, ⟨179, true, (13223/62500)⟩, ⟨69, true, (48821/500000)⟩, ⟨369, false, (475371/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [58, 26, 81, 30, 8, 46, 86], ⟨267, true, (26373/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 27, 82, 31, 83, 38, 15], ⟨167, true, (2197/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [24, 35, 55, 85, 86, 82, 45], ⟨478, true, (128121/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [60, 79, 39, 81, 51, 50, 93], ⟨237, true, (160589/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [61, 80, 40, 82, 17, 86, 6], ⟨367, true, (74737/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [59, 16, 41, 38, 56, 45, 40], ⟨37, true, (29561/125000)⟩⟩, ⟨.polynomial 47, [56, 79], ⟨289, true, (481849/1000000)⟩⟩, ⟨.polynomial 49, [99, 2], ⟨35, true, (187331/250000)⟩⟩]
def state29 : List Endpoint := [⟨35, true, (187331/250000)⟩, ⟨289, true, (481849/1000000)⟩, ⟨37, true, (29561/125000)⟩, ⟨367, true, (74737/500000)⟩, ⟨237, true, (160589/1000000)⟩, ⟨478, true, (128121/1000000)⟩, ⟨167, true, (2197/20000)⟩, ⟨267, true, (26373/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [100, 19], ⟨58, true, (353417/500000)⟩⟩, ⟨.polynomial 51, [101, 20], ⟨89, true, (353417/500000)⟩⟩, ⟨.polynomial 52, [89, 8], ⟨124, true, (7097/10000)⟩⟩, ⟨.polynomial 53, [12, 107, 100], ⟨24, true, (170533/500000)⟩⟩, ⟨.polynomial 95, [83, 6, 95], ⟨57, false, (544263/1000000)⟩⟩, ⟨.polynomial 54, [109, 45, 10], ⟨48, true, (387829/1000000)⟩⟩, ⟨.polynomial 57, [106, 20, 24], ⟨79, true, (3467/10000)⟩⟩, ⟨.polynomial 58, [11, 103, 98], ⟨235, true, (346589/1000000)⟩⟩]
def state30 : List Endpoint := [⟨235, true, (346589/1000000)⟩, ⟨79, true, (3467/10000)⟩, ⟨48, true, (387829/1000000)⟩, ⟨57, false, (544263/1000000)⟩, ⟨24, true, (170533/500000)⟩, ⟨124, true, (7097/10000)⟩, ⟨89, true, (353417/500000)⟩, ⟨58, true, (353417/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [24, 103, 98], ⟨123, true, (83089/250000)⟩⟩, ⟨.polynomial 60, [106, 16, 96], ⟨246, true, (63573/200000)⟩⟩, ⟨.polynomial 96, [107, 34, 44], ⟨249, true, (442019/1000000)⟩⟩, ⟨.polynomial 85, [106, 23, 47], ⟨128, true, (202247/500000)⟩⟩, ⟨.polynomial 61, [107, 106, 34], ⟨129, true, (63107/200000)⟩⟩, ⟨.polynomial 63, [24, 102, 96], ⟨389, true, (75583/250000)⟩⟩, ⟨.polynomial 64, [101, 19, 33], ⟨468, true, (65621/200000)⟩⟩, ⟨.polynomial 65, [99, 28, 98], ⟨189, true, (6212/15625)⟩⟩]
def state31 : List Endpoint := [⟨189, true, (6212/15625)⟩, ⟨468, true, (65621/200000)⟩, ⟨389, true, (75583/250000)⟩, ⟨129, true, (63107/200000)⟩, ⟨128, true, (202247/500000)⟩, ⟨249, true, (442019/1000000)⟩, ⟨246, true, (63573/200000)⟩, ⟨123, true, (83089/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨189, true, (6212/15625)⟩, ⟨468, true, (65621/200000)⟩, ⟨389, true, (75583/250000)⟩, ⟨129, true, (63107/200000)⟩, ⟨128, true, (202247/500000)⟩, ⟨249, true, (442019/1000000)⟩, ⟨246, true, (63573/200000)⟩, ⟨123, true, (83089/250000)⟩, ⟨235, true, (346589/1000000)⟩, ⟨79, true, (3467/10000)⟩, ⟨48, true, (387829/1000000)⟩, ⟨57, false, (544263/1000000)⟩, ⟨24, true, (170533/500000)⟩, ⟨124, true, (7097/10000)⟩, ⟨89, true, (353417/500000)⟩, ⟨58, true, (353417/500000)⟩, ⟨35, true, (187331/250000)⟩, ⟨289, true, (481849/1000000)⟩, ⟨37, true, (29561/125000)⟩, ⟨367, true, (74737/500000)⟩, ⟨237, true, (160589/1000000)⟩, ⟨478, true, (128121/1000000)⟩, ⟨127, true, (367677/1000000)⟩, ⟨378, true, (29083/250000)⟩, ⟨179, true, (13223/62500)⟩, ⟨369, false, (475371/1000000)⟩, ⟨236, true, (36589/250000)⟩, ⟨679, true, (78029/500000)⟩, ⟨678, true, (13373/125000)⟩, ⟨137, false, (194099/500000)⟩, ⟨356, true, (433557/1000000)⟩, ⟨169, true, (25907/200000)⟩, ⟨135, false, (871121/1000000)⟩, ⟨279, true, (202379/1000000)⟩, ⟨359, true, (68031/200000)⟩, ⟨125, true, (404727/1000000)⟩, ⟨57, true, (353763/1000000)⟩, ⟨45, true, (424189/1000000)⟩, ⟨356, false, (307189/500000)⟩, ⟨25, true, (329853/1000000)⟩, ⟨259, true, (201773/1000000)⟩, ⟨15, true, (141641/1000000)⟩, ⟨78, true, (41677/250000)⟩, ⟨38, true, (58617/500000)⟩, ⟨59, true, (32979/250000)⟩, ⟨345, true, (128879/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 27, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 53, 55, 56, 59, 62, 63, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 86, [91, 15, 39, 43, 62], ⟨28, true, (119491/1000000)⟩⟩, ⟨.polynomial 66, [17, 84, 19, 87, 12], ⟨36, true, (2632/15625)⟩⟩, ⟨.polynomial 5, [90, 17, 12, 88, 60], ⟨68, true, (30247/200000)⟩⟩, ⟨.polynomial 67, [89, 17, 47, 0, 60], ⟨69, true, (4893/50000)⟩⟩, ⟨.polynomial 87, [16, 26, 94, 84, 58], ⟨27, true, (155683/1000000)⟩⟩, ⟨.polynomial 88, [21, 80, 48, 50, 68], ⟨358, true, (104711/1000000)⟩⟩, ⟨.polynomial 89, [22, 77, 43, 0, 63], ⟨345, true, (130317/1000000)⟩⟩, ⟨.polynomial 7, [23, 75, 48, 41, 39], ⟨59, true, (16913/125000)⟩⟩]
def state32 : List Endpoint := [⟨59, true, (16913/125000)⟩, ⟨345, true, (130317/1000000)⟩, ⟨358, true, (104711/1000000)⟩, ⟨27, true, (155683/1000000)⟩, ⟨69, true, (4893/50000)⟩, ⟨68, true, (30247/200000)⟩, ⟨36, true, (2632/15625)⟩, ⟨28, true, (119491/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 9, [21, 81, 86, 84, 63], ⟨146, true, (179059/1000000)⟩⟩, ⟨.polynomial 68, [45, 32, 51, 83, 69], ⟨578, true, (137093/1000000)⟩⟩, ⟨.polynomial 12, [46, 82, 19, 84, 70], ⟨579, true, (1261/8000)⟩⟩, ⟨.polynomial 15, [10, 13, 25, 92, 62], ⟨38, true, (29473/250000)⟩⟩, ⟨.polynomial 18, [93, 12, 16, 14, 63], ⟨138, true, (184331/1000000)⟩⟩, ⟨.polynomial 71, [29, 90, 47, 102, 5, 39, 72], ⟨256, true, (145707/1000000)⟩⟩, ⟨.polynomial 72, [51, 91, 100, 19, 102, 54, 78], ⟨456, true, (242869/1000000)⟩⟩, ⟨.polynomial 73, [101, 48, 98, 55, 51, 92, 79], ⟨567, true, (172357/1000000)⟩⟩]
def state33 : List Endpoint := [⟨567, true, (172357/1000000)⟩, ⟨456, true, (242869/1000000)⟩, ⟨256, true, (145707/1000000)⟩, ⟨138, true, (184331/1000000)⟩, ⟨38, true, (29473/250000)⟩, ⟨579, true, (1261/8000)⟩, ⟨578, true, (137093/1000000)⟩, ⟨146, true, (179059/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 74, [99, 10, 44, 32, 13, 90, 54], ⟨78, true, (6769/40000)⟩⟩, ⟨.polynomial 90, [85, 15, 101, 47, 9, 90, 42], ⟨15, true, (36061/250000)⟩⟩, ⟨.polynomial 75, [55, 41, 89, 36, 28, 92, 75], ⟨347, true, (122669/1000000)⟩⟩, ⟨.polynomial 91, [54, 91, 87, 39, 22, 93, 48], ⟨259, true, (13189/62500)⟩⟩, ⟨.polynomial 76, [36, 51, 54, 105, 12, 93, 79], ⟨156, true, (42489/250000)⟩⟩, ⟨.polynomial 27, [9, 52, 23, 106, 35, 94, 80], ⟨168, true, (131271/1000000)⟩⟩, ⟨.polynomial 78, [104, 89, 35, 45, 29, 43, 72], ⟨278, true, (41001/250000)⟩⟩, ⟨.polynomial 79, [60, 89, 94, 32, 33, 12, 80], ⟨479, true, (9481/62500)⟩⟩]
def state34 : List Endpoint := [⟨479, true, (9481/62500)⟩, ⟨278, true, (41001/250000)⟩, ⟨168, true, (131271/1000000)⟩, ⟨156, true, (42489/250000)⟩, ⟨259, true, (13189/62500)⟩, ⟨347, true, (122669/1000000)⟩, ⟨15, true, (36061/250000)⟩, ⟨78, true, (6769/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [19, 111, 104], ⟨24, true, (341683/1000000)⟩⟩, ⟨.polynomial 31, [114, 111, 11], ⟨25, true, (331707/1000000)⟩⟩, ⟨.polynomial 80, [115, 22, 103], ⟨29, true, (14193/50000)⟩⟩, ⟨.polynomial 93, [89, 25, 113], ⟨356, false, (612303/1000000)⟩⟩, ⟨.polynomial 32, [26, 113, 101], ⟨13, true, (22153/62500)⟩⟩, ⟨.polynomial 33, [117, 115, 14], ⟨45, true, (428869/1000000)⟩⟩, ⟨.polynomial 81, [117, 13, 51], ⟨48, true, (195173/500000)⟩⟩, ⟨.polynomial 36, [117, 114, 15], ⟨57, true, (358357/1000000)⟩⟩]
def state35 : List Endpoint := [⟨57, true, (358357/1000000)⟩, ⟨48, true, (195173/500000)⟩, ⟨45, true, (428869/1000000)⟩, ⟨13, true, (22153/62500)⟩, ⟨356, false, (612303/1000000)⟩, ⟨29, true, (14193/50000)⟩, ⟨25, true, (331707/1000000)⟩, ⟨24, true, (341683/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [115, 28, 59], ⟨79, true, (173459/500000)⟩⟩, ⟨.polynomial 82, [19, 111, 12], ⟨125, true, (408663/1000000)⟩⟩, ⟨.polynomial 43, [108, 106, 23], ⟨359, true, (2749/8000)⟩⟩, ⟨.polynomial 83, [19, 25, 63], ⟨568, true, (208217/500000)⟩⟩, ⟨.polynomial 45, [3, 100], ⟨279, true, (104117/500000)⟩⟩, ⟨.polynomial 94, [30], ⟨135, false, (869683/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [103, 24, 124, 127, 122, 41, 106], ⟨169, true, (16209/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [103, 116, 35, 128, 55, 47, 4], ⟨356, true, (218297/500000)⟩⟩]
def state36 : List Endpoint := [⟨356, true, (218297/500000)⟩, ⟨169, true, (16209/125000)⟩, ⟨135, false, (869683/1000000)⟩, ⟨279, true, (104117/500000)⟩, ⟨568, true, (208217/500000)⟩, ⟨359, true, (2749/8000)⟩, ⟨125, true, (408663/1000000)⟩, ⟨79, true, (173459/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨356, true, (218297/500000)⟩, ⟨169, true, (16209/125000)⟩, ⟨135, false, (869683/1000000)⟩, ⟨279, true, (104117/500000)⟩, ⟨568, true, (208217/500000)⟩, ⟨359, true, (2749/8000)⟩, ⟨125, true, (408663/1000000)⟩, ⟨79, true, (173459/500000)⟩, ⟨57, true, (358357/1000000)⟩, ⟨48, true, (195173/500000)⟩, ⟨45, true, (428869/1000000)⟩, ⟨13, true, (22153/62500)⟩, ⟨356, false, (612303/1000000)⟩, ⟨29, true, (14193/50000)⟩, ⟨25, true, (331707/1000000)⟩, ⟨24, true, (341683/1000000)⟩, ⟨479, true, (9481/62500)⟩, ⟨278, true, (41001/250000)⟩, ⟨168, true, (131271/1000000)⟩, ⟨259, true, (13189/62500)⟩, ⟨347, true, (122669/1000000)⟩, ⟨15, true, (36061/250000)⟩, ⟨78, true, (6769/40000)⟩, ⟨567, true, (172357/1000000)⟩, ⟨456, true, (242869/1000000)⟩, ⟨256, true, (145707/1000000)⟩, ⟨138, true, (184331/1000000)⟩, ⟨38, true, (29473/250000)⟩, ⟨578, true, (137093/1000000)⟩, ⟨146, true, (179059/1000000)⟩, ⟨59, true, (16913/125000)⟩, ⟨345, true, (130317/1000000)⟩, ⟨36, true, (2632/15625)⟩, ⟨28, true, (119491/1000000)⟩, ⟨189, true, (6212/15625)⟩, ⟨468, true, (65621/200000)⟩, ⟨389, true, (75583/250000)⟩, ⟨129, true, (63107/200000)⟩, ⟨246, true, (63573/200000)⟩, ⟨123, true, (83089/250000)⟩, ⟨235, true, (346589/1000000)⟩, ⟨57, false, (544263/1000000)⟩, ⟨124, true, (7097/10000)⟩, ⟨89, true, (353417/500000)⟩, ⟨58, true, (353417/500000)⟩, ⟨35, true, (187331/250000)⟩, ⟨289, true, (481849/1000000)⟩, ⟨37, true, (29561/125000)⟩, ⟨367, true, (74737/500000)⟩, ⟨237, true, (160589/1000000)⟩, ⟨378, true, (29083/250000)⟩, ⟨179, true, (13223/62500)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 38, 39, 40, 41, 42, 43, 46, 47, 48, 51, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [68, 80, 8, 47, 11, 2], ⟨137, false, (382701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 80, 92, 33, 23, 51, 74], ⟨678, true, (21477/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [69, 81, 93, 34, 9, 80, 53], ⟨679, true, (160719/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [67, 27, 95, 97, 18, 17], ⟨26, true, (93033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [68, 28, 96, 98, 13, 48], ⟨68, true, (151583/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [46, 28, 94, 97, 101, 45, 54], ⟨236, true, (3697/25000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [47, 29, 95, 98, 71, 11, 84], ⟨369, false, (472587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [70, 11, 2, 99, 37, 50], ⟨69, true, (98499/1000000)⟩⟩]
def state37 : List Endpoint := [⟨69, true, (98499/1000000)⟩, ⟨369, false, (472587/1000000)⟩, ⟨236, true, (3697/25000)⟩, ⟨68, true, (151583/1000000)⟩, ⟨26, true, (93033/1000000)⟩, ⟨679, true, (160719/1000000)⟩, ⟨678, true, (21477/200000)⟩, ⟨137, false, (382701/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 36, 30, 16, 98, 82, 42], ⟨179, true, (54413/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,8, false⟩, [62, 6, 1, 98, 42, 26, 55], ⟨268, true, (182367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 26, 13, 96, 97, 91, 46], ⟨378, true, (116361/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [69, 12, 94, 95, 98, 37, 47], ⟨368, true, (74411/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [67, 28, 90, 32, 108, 27, 25], ⟨27, true, (78163/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [68, 29, 91, 33, 52, 55, 50], ⟨127, true, (73777/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [69, 30, 92, 34, 8, 52, 97], ⟨267, true, (66391/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 31, 93, 35, 94, 44, 16], ⟨167, true, (110011/1000000)⟩⟩]
def state38 : List Endpoint := [⟨167, true, (110011/1000000)⟩, ⟨267, true, (66391/500000)⟩, ⟨127, true, (73777/200000)⟩, ⟨27, true, (78163/500000)⟩, ⟨368, true, (74411/500000)⟩, ⟨378, true, (116361/1000000)⟩, ⟨268, true, (182367/1000000)⟩, ⟨179, true, (54413/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [28, 39, 64, 96, 97, 93, 51], ⟨478, true, (128709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [71, 90, 45, 92, 57, 56, 104], ⟨237, true, (162371/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [72, 91, 46, 93, 18, 97, 6], ⟨367, true, (150027/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [71, 17, 47, 42, 64, 51, 46], ⟨37, true, (238279/1000000)⟩⟩, ⟨.polynomial 47, [63, 90], ⟨289, true, (482841/1000000)⟩⟩, ⟨.polynomial 49, [110, 2], ⟨35, true, (749877/1000000)⟩⟩, ⟨.polynomial 50, [111, 20], ⟨58, true, (141447/200000)⟩⟩, ⟨.polynomial 51, [112, 21], ⟨89, true, (141447/200000)⟩⟩]
def state39 : List Endpoint := [⟨89, true, (141447/200000)⟩, ⟨58, true, (141447/200000)⟩, ⟨35, true, (749877/1000000)⟩, ⟨289, true, (482841/1000000)⟩, ⟨37, true, (238279/1000000)⟩, ⟨367, true, (150027/1000000)⟩, ⟨237, true, (162371/1000000)⟩, ⟨478, true, (128709/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨89, true, (141447/200000)⟩, ⟨58, true, (141447/200000)⟩, ⟨35, true, (749877/1000000)⟩, ⟨289, true, (482841/1000000)⟩, ⟨37, true, (238279/1000000)⟩, ⟨367, true, (150027/1000000)⟩, ⟨237, true, (162371/1000000)⟩, ⟨478, true, (128709/1000000)⟩, ⟨167, true, (110011/1000000)⟩, ⟨267, true, (66391/500000)⟩, ⟨127, true, (73777/200000)⟩, ⟨27, true, (78163/500000)⟩, ⟨368, true, (74411/500000)⟩, ⟨378, true, (116361/1000000)⟩, ⟨268, true, (182367/1000000)⟩, ⟨179, true, (54413/250000)⟩, ⟨69, true, (98499/1000000)⟩, ⟨369, false, (472587/1000000)⟩, ⟨236, true, (3697/25000)⟩, ⟨26, true, (93033/1000000)⟩, ⟨679, true, (160719/1000000)⟩, ⟨678, true, (21477/200000)⟩, ⟨137, false, (382701/1000000)⟩, ⟨356, true, (218297/500000)⟩, ⟨169, true, (16209/125000)⟩, ⟨135, false, (869683/1000000)⟩, ⟨279, true, (104117/500000)⟩, ⟨359, true, (2749/8000)⟩, ⟨125, true, (408663/1000000)⟩, ⟨57, true, (358357/1000000)⟩, ⟨45, true, (428869/1000000)⟩, ⟨356, false, (612303/1000000)⟩, ⟨479, true, (9481/62500)⟩, ⟨168, true, (131271/1000000)⟩, ⟨259, true, (13189/62500)⟩, ⟨15, true, (36061/250000)⟩, ⟨78, true, (6769/40000)⟩, ⟨256, true, (145707/1000000)⟩, ⟨38, true, (29473/250000)⟩, ⟨59, true, (16913/125000)⟩, ⟨345, true, (130317/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨134, false, (861047/1000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 34, 36, 40, 42, 43, 45, 46, 49, 51, 54, 55, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 52, [65, 8], ⟨124, true, (709861/1000000)⟩⟩, ⟨.polynomial 53, [12, 83, 76], ⟨24, true, (171163/500000)⟩⟩, ⟨.polynomial 97, [21, 83, 39], ⟨25, true, (16587/50000)⟩⟩, ⟨.polynomial 95, [60, 7, 72], ⟨57, false, (67809/125000)⟩⟩, ⟨.polynomial 54, [86, 40, 11], ⟨48, true, (195467/500000)⟩⟩, ⟨.polynomial 57, [83, 21, 25], ⟨79, true, (176109/500000)⟩⟩, ⟨.polynomial 58, [12, 80, 75], ⟨235, true, (348371/1000000)⟩⟩, ⟨.polynomial 59, [25, 80, 75], ⟨123, true, (8347/25000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (8347/25000)⟩, ⟨235, true, (348371/1000000)⟩, ⟨79, true, (176109/500000)⟩, ⟨48, true, (195467/500000)⟩, ⟨57, false, (67809/125000)⟩, ⟨25, true, (16587/50000)⟩, ⟨24, true, (171163/500000)⟩, ⟨124, true, (709861/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 60, [83, 17, 73], ⟨246, true, (159391/500000)⟩⟩, ⟨.polynomial 96, [84, 35, 41], ⟨249, true, (45293/100000)⟩⟩, ⟨.polynomial 85, [83, 24, 43], ⟨128, true, (203319/500000)⟩⟩, ⟨.polynomial 61, [84, 83, 35], ⟨129, true, (39459/125000)⟩⟩, ⟨.polynomial 63, [25, 79, 73], ⟨389, true, (302361/1000000)⟩⟩, ⟨.polynomial 64, [78, 20, 34], ⟨468, true, (164547/500000)⟩⟩, ⟨.polynomial 65, [76, 29, 75], ⟨189, true, (100913/250000)⟩⟩, ⟨.polynomial 86, [100, 16, 12, 53, 72], ⟨28, true, (30009/250000)⟩⟩]
def state41 : List Endpoint := [⟨28, true, (30009/250000)⟩, ⟨189, true, (100913/250000)⟩, ⟨468, true, (164547/500000)⟩, ⟨389, true, (302361/1000000)⟩, ⟨129, true, (39459/125000)⟩, ⟨128, true, (203319/500000)⟩, ⟨249, true, (45293/100000)⟩, ⟨246, true, (159391/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 98, [14, 97, 13, 99, 69], ⟨26, true, (46563/500000)⟩⟩, ⟨.polynomial 66, [19, 95, 21, 98, 13], ⟨36, true, (84703/500000)⟩⟩, ⟨.polynomial 5, [101, 19, 13, 99, 71], ⟨68, true, (151719/1000000)⟩⟩, ⟨.polynomial 67, [100, 19, 58, 0, 71], ⟨69, true, (98563/1000000)⟩⟩, ⟨.polynomial 87, [18, 30, 104, 95, 69], ⟨27, true, (78351/500000)⟩⟩, ⟨.polynomial 88, [23, 91, 59, 61, 79], ⟨358, true, (105089/1000000)⟩⟩, ⟨.polynomial 89, [24, 88, 52, 0, 74], ⟨345, true, (1639/12500)⟩⟩, ⟨.polynomial 7, [25, 86, 58, 50, 48], ⟨59, true, (137181/1000000)⟩⟩]
def state42 : List Endpoint := [⟨59, true, (137181/1000000)⟩, ⟨345, true, (1639/12500)⟩, ⟨358, true, (105089/1000000)⟩, ⟨27, true, (78351/500000)⟩, ⟨69, true, (98563/1000000)⟩, ⟨68, true, (151719/1000000)⟩, ⟨36, true, (84703/500000)⟩, ⟨26, true, (46563/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 9, [23, 92, 97, 95, 74], ⟨146, true, (179083/1000000)⟩⟩, ⟨.polynomial 68, [54, 38, 61, 94, 80], ⟨578, true, (69489/500000)⟩⟩, ⟨.polynomial 12, [55, 93, 20, 95, 81], ⟨579, true, (1599/10000)⟩⟩, ⟨.polynomial 15, [11, 14, 27, 103, 73], ⟨38, true, (11813/100000)⟩⟩, ⟨.polynomial 18, [104, 13, 17, 15, 74], ⟨138, true, (185749/1000000)⟩⟩, ⟨.polynomial 71, [31, 101, 56, 12, 5, 47, 83], ⟨256, true, (146791/1000000)⟩⟩, ⟨.polynomial 72, [60, 102, 111, 20, 113, 64, 89], ⟨456, true, (124259/500000)⟩⟩, ⟨.polynomial 73, [112, 57, 109, 65, 60, 103, 90], ⟨567, true, (176837/1000000)⟩⟩]
def state43 : List Endpoint := [⟨567, true, (176837/1000000)⟩, ⟨456, true, (124259/500000)⟩, ⟨256, true, (146791/1000000)⟩, ⟨138, true, (185749/1000000)⟩, ⟨38, true, (11813/100000)⟩, ⟨579, true, (1599/10000)⟩, ⟨578, true, (69489/500000)⟩, ⟨146, true, (179083/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 74, [110, 10, 53, 34, 13, 101, 63], ⟨78, true, (85259/500000)⟩⟩, ⟨.polynomial 90, [96, 15, 112, 56, 9, 101, 50], ⟨15, true, (146249/1000000)⟩⟩, ⟨.polynomial 75, [64, 47, 100, 38, 29, 103, 86], ⟨347, true, (4953/40000)⟩⟩, ⟨.polynomial 91, [63, 102, 98, 41, 23, 104, 57], ⟨259, true, (107739/500000)⟩⟩, ⟨.polynomial 76, [38, 60, 63, 116, 12, 104, 90], ⟨156, true, (170763/1000000)⟩⟩, ⟨.polynomial 27, [9, 61, 24, 117, 37, 105, 91], ⟨168, true, (8211/62500)⟩⟩, ⟨.polynomial 77, [40, 59, 107, 19, 67, 50, 79], ⟨37, true, (238347/1000000)⟩⟩, ⟨.polynomial 78, [116, 101, 38, 52, 31, 46, 84], ⟨278, true, (20563/125000)⟩⟩]
def state44 : List Endpoint := [⟨278, true, (20563/125000)⟩, ⟨37, true, (238347/1000000)⟩, ⟨168, true, (8211/62500)⟩, ⟨156, true, (170763/1000000)⟩, ⟨259, true, (107739/500000)⟩, ⟨347, true, (4953/40000)⟩, ⟨15, true, (146249/1000000)⟩, ⟨78, true, (85259/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨278, true, (20563/125000)⟩, ⟨37, true, (238347/1000000)⟩, ⟨168, true, (8211/62500)⟩, ⟨156, true, (170763/1000000)⟩, ⟨259, true, (107739/500000)⟩, ⟨347, true, (4953/40000)⟩, ⟨15, true, (146249/1000000)⟩, ⟨78, true, (85259/500000)⟩, ⟨567, true, (176837/1000000)⟩, ⟨456, true, (124259/500000)⟩, ⟨256, true, (146791/1000000)⟩, ⟨138, true, (185749/1000000)⟩, ⟨38, true, (11813/100000)⟩, ⟨579, true, (1599/10000)⟩, ⟨578, true, (69489/500000)⟩, ⟨146, true, (179083/1000000)⟩, ⟨59, true, (137181/1000000)⟩, ⟨345, true, (1639/12500)⟩, ⟨27, true, (78351/500000)⟩, ⟨69, true, (98563/1000000)⟩, ⟨36, true, (84703/500000)⟩, ⟨26, true, (46563/500000)⟩, ⟨28, true, (30009/250000)⟩, ⟨189, true, (100913/250000)⟩, ⟨468, true, (164547/500000)⟩, ⟨389, true, (302361/1000000)⟩, ⟨129, true, (39459/125000)⟩, ⟨246, true, (159391/500000)⟩, ⟨123, true, (8347/25000)⟩, ⟨235, true, (348371/1000000)⟩, ⟨79, true, (176109/500000)⟩, ⟨48, true, (195467/500000)⟩, ⟨124, true, (709861/1000000)⟩, ⟨89, true, (141447/200000)⟩, ⟨58, true, (141447/200000)⟩, ⟨35, true, (749877/1000000)⟩, ⟨289, true, (482841/1000000)⟩, ⟨367, true, (150027/1000000)⟩, ⟨237, true, (162371/1000000)⟩, ⟨478, true, (128709/1000000)⟩, ⟨378, true, (116361/1000000)⟩, ⟨179, true, (54413/250000)⟩, ⟨679, true, (160719/1000000)⟩, ⟨678, true, (21477/200000)⟩, ⟨45, true, (428869/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨249, false, (5208413881/6250000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 39, 40, 41, 42, 43, 45, 46, 47, 53, 55, 60, 61, 70, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 79, [44, 64, 69, 30, 31, 13, 55], ⟨479, true, (77177/500000)⟩⟩, ⟨.polynomial 92, [19, 86, 79], ⟨24, true, (171351/500000)⟩⟩, ⟨.polynomial 31, [23, 86, 12], ⟨25, true, (332917/1000000)⟩⟩, ⟨.polynomial 80, [24, 22, 78], ⟨29, true, (284689/1000000)⟩⟩, ⟨.polynomial 93, [64, 24, 88], ⟨356, false, (122269/200000)⟩⟩, ⟨.polynomial 99, [65, 6, 77], ⟨57, false, (135601/250000)⟩⟩, ⟨.polynomial 32, [26, 89, 77], ⟨13, true, (177703/500000)⟩⟩, ⟨.polynomial 33, [93, 91, 16], ⟨45, true, (217259/500000)⟩⟩]
def state45 : List Endpoint := [⟨45, true, (217259/500000)⟩, ⟨13, true, (177703/500000)⟩, ⟨57, false, (135601/250000)⟩, ⟨356, false, (122269/200000)⟩, ⟨29, true, (284689/1000000)⟩, ⟨25, true, (332917/1000000)⟩, ⟨24, true, (171351/500000)⟩, ⟨479, true, (77177/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 81, [93, 15, 47], ⟨48, true, (392227/1000000)⟩⟩, ⟨.polynomial 36, [93, 90, 17], ⟨57, true, (362837/1000000)⟩⟩, ⟨.polynomial 38, [91, 29, 52], ⟨79, true, (176141/500000)⟩⟩, ⟨.polynomial 100, [63, 38, 87], ⟨146, false, (89853/200000)⟩⟩, ⟨.polynomial 82, [22, 88, 15], ⟨125, true, (205277/500000)⟩⟩, ⟨.polynomial 43, [85, 83, 26], ⟨359, true, (3459/10000)⟩⟩, ⟨.polynomial 83, [22, 28, 57], ⟨568, true, (529/1250)⟩⟩, ⟨.polynomial 45, [4, 77], ⟨279, true, (105727/500000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (105727/500000)⟩, ⟨568, true, (529/1250)⟩, ⟨359, true, (3459/10000)⟩, ⟨125, true, (205277/500000)⟩, ⟨146, false, (89853/200000)⟩, ⟨79, true, (176141/500000)⟩, ⟨57, true, (362837/1000000)⟩, ⟨48, true, (392227/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 101, [25, 4], ⟨145, true, (139377/1000000)⟩⟩, ⟨.polynomial 102, [0], ⟨134, false, (860623/1000000)⟩⟩, ⟨.polynomial 94, [35], ⟨135, false, (10861/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [82, 29, 103, 40, 101, 45, 85], ⟨169, true, (25939/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [82, 95, 39, 41, 55, 49, 6], ⟨356, true, (438363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [81, 93, 11, 22, 14, 2], ⟨137, false, (94439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 93, 105, 42, 29, 62, 87], ⟨678, true, (13447/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [82, 94, 106, 43, 12, 93, 64], ⟨679, true, (20409/125000)⟩⟩]
def state47 : List Endpoint := [⟨679, true, (20409/125000)⟩, ⟨678, true, (13447/125000)⟩, ⟨137, false, (94439/250000)⟩, ⟨356, true, (438363/1000000)⟩, ⟨169, true, (25939/200000)⟩, ⟨135, false, (10861/12500)⟩, ⟨134, false, (860623/1000000)⟩, ⟨145, true, (139377/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [80, 33, 108, 110, 22, 21], ⟨26, true, (93341/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [81, 34, 109, 111, 16, 59], ⟨68, true, (75949/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [20, 34, 107, 110, 61, 27], ⟨36, true, (169439/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [21, 35, 108, 111, 115, 56, 65], ⟨236, true, (148679/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [22, 36, 109, 112, 85, 14, 98], ⟨369, false, (58871/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [84, 14, 3, 113, 45, 62], ⟨69, true, (24729/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 44, 37, 20, 112, 96, 53], ⟨179, true, (221731/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,8, false⟩, [77, 7, 1, 112, 53, 31, 67], ⟨268, true, (45751/250000)⟩⟩]
def state48 : List Endpoint := [⟨268, true, (45751/250000)⟩, ⟨179, true, (221731/1000000)⟩, ⟨69, true, (24729/250000)⟩, ⟨369, false, (58871/125000)⟩, ⟨236, true, (148679/1000000)⟩, ⟨36, true, (169439/1000000)⟩, ⟨68, true, (75949/500000)⟩, ⟨26, true, (93341/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 31, 16, 110, 111, 105, 57], ⟨378, true, (29091/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [83, 13, 108, 109, 112, 44, 58], ⟨368, true, (14909/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [82, 33, 104, 39, 122, 32, 30], ⟨27, true, (78447/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [83, 34, 105, 40, 63, 67, 61], ⟨127, true, (184689/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [84, 35, 106, 41, 8, 63, 111], ⟨267, true, (26653/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [85, 36, 107, 42, 108, 52, 17], ⟨167, true, (4403/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [33, 46, 75, 110, 111, 107, 62], ⟨478, true, (25783/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [86, 104, 53, 106, 68, 67, 118], ⟨237, true, (16339/100000)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (16339/100000)⟩, ⟨478, true, (25783/200000)⟩, ⟨167, true, (4403/40000)⟩, ⟨267, true, (26653/200000)⟩, ⟨127, true, (184689/500000)⟩, ⟨27, true, (78447/500000)⟩, ⟨368, true, (14909/100000)⟩, ⟨378, true, (29091/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨237, true, (16339/100000)⟩, ⟨478, true, (25783/200000)⟩, ⟨167, true, (4403/40000)⟩, ⟨267, true, (26653/200000)⟩, ⟨127, true, (184689/500000)⟩, ⟨27, true, (78447/500000)⟩, ⟨368, true, (14909/100000)⟩, ⟨378, true, (29091/250000)⟩, ⟨268, true, (45751/250000)⟩, ⟨179, true, (221731/1000000)⟩, ⟨69, true, (24729/250000)⟩, ⟨369, false, (58871/125000)⟩, ⟨236, true, (148679/1000000)⟩, ⟨36, true, (169439/1000000)⟩, ⟨26, true, (93341/1000000)⟩, ⟨679, true, (20409/125000)⟩, ⟨678, true, (13447/125000)⟩, ⟨137, false, (94439/250000)⟩, ⟨356, true, (438363/1000000)⟩, ⟨169, true, (25939/200000)⟩, ⟨135, false, (10861/12500)⟩, ⟨134, false, (860623/1000000)⟩, ⟨279, true, (105727/500000)⟩, ⟨359, true, (3459/10000)⟩, ⟨125, true, (205277/500000)⟩, ⟨57, true, (362837/1000000)⟩, ⟨45, true, (217259/500000)⟩, ⟨479, true, (77177/500000)⟩, ⟨168, true, (8211/62500)⟩, ⟨259, true, (107739/500000)⟩, ⟨15, true, (146249/1000000)⟩, ⟨78, true, (85259/500000)⟩, ⟨567, true, (176837/1000000)⟩, ⟨256, true, (146791/1000000)⟩, ⟨38, true, (11813/100000)⟩, ⟨578, true, (69489/500000)⟩, ⟨59, true, (137181/1000000)⟩, ⟨345, true, (1639/12500)⟩, ⟨89, true, (141447/200000)⟩, ⟨35, true, (749877/1000000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 30, 32, 39, 42, 44, 46, 47, 48, 50, 52, 54, 56, 57, 73, 75, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 59, 35, 61, 18, 65, 6], ⟨367, true, (75157/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [41, 17, 36, 33, 40, 14, 35], ⟨37, true, (14943/62500)⟩⟩, ⟨.polynomial 47, [40, 58], ⟨289, true, (96623/200000)⟩⟩, ⟨.polynomial 49, [78, 2], ⟨35, true, (187541/250000)⟩⟩, ⟨.polynomial 50, [79, 20], ⟨58, true, (353713/500000)⟩⟩, ⟨.polynomial 51, [80, 21], ⟨89, true, (353713/500000)⟩⟩, ⟨.polynomial 52, [68, 8], ⟨124, true, (28397/40000)⟩⟩, ⟨.polynomial 53, [12, 86, 79], ⟨24, true, (171447/500000)⟩⟩]
def state50 : List Endpoint := [⟨24, true, (171447/500000)⟩, ⟨124, true, (28397/40000)⟩, ⟨89, true, (353713/500000)⟩, ⟨58, true, (353713/500000)⟩, ⟨35, true, (187541/250000)⟩, ⟨289, true, (96623/200000)⟩, ⟨37, true, (14943/62500)⟩, ⟨367, true, (75157/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 97, [22, 86, 41], ⟨25, true, (83283/250000)⟩⟩, ⟨.polynomial 103, [63, 22, 87], ⟨356, false, (38207/62500)⟩⟩, ⟨.polynomial 95, [64, 8, 76], ⟨57, false, (541663/1000000)⟩⟩, ⟨.polynomial 54, [90, 42, 12], ⟨48, true, (392433/1000000)⟩⟩, ⟨.polynomial 57, [87, 22, 27], ⟨79, true, (88797/250000)⟩⟩, ⟨.polynomial 58, [13, 84, 79], ⟨235, true, (34939/100000)⟩⟩, ⟨.polynomial 59, [26, 84, 79], ⟨123, true, (334679/1000000)⟩⟩, ⟨.polynomial 60, [87, 18, 77], ⟨246, true, (63853/200000)⟩⟩]
def state51 : List Endpoint := [⟨246, true, (63853/200000)⟩, ⟨123, true, (334679/1000000)⟩, ⟨235, true, (34939/100000)⟩, ⟨79, true, (88797/250000)⟩, ⟨48, true, (392433/1000000)⟩, ⟨57, false, (541663/1000000)⟩, ⟨356, false, (38207/62500)⟩, ⟨25, true, (83283/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 96, [88, 38, 43], ⟨249, true, (57351/125000)⟩⟩, ⟨.polynomial 85, [87, 25, 45], ⟨128, true, (20369/50000)⟩⟩, ⟨.polynomial 61, [88, 87, 37], ⟨129, true, (63139/200000)⟩⟩, ⟨.polynomial 63, [26, 83, 77], ⟨389, true, (75591/250000)⟩⟩, ⟨.polynomial 64, [82, 21, 36], ⟨468, true, (329491/1000000)⟩⟩, ⟨.polynomial 65, [80, 30, 79], ⟨189, true, (407731/1000000)⟩⟩, ⟨.polynomial 86, [104, 17, 13, 56, 76], ⟨28, true, (24067/200000)⟩⟩, ⟨.polynomial 98, [15, 101, 14, 103, 73], ⟨26, true, (93397/1000000)⟩⟩]
def state52 : List Endpoint := [⟨26, true, (93397/1000000)⟩, ⟨28, true, (24067/200000)⟩, ⟨189, true, (407731/1000000)⟩, ⟨468, true, (329491/1000000)⟩, ⟨389, true, (75591/250000)⟩, ⟨129, true, (63139/200000)⟩, ⟨128, true, (20369/50000)⟩, ⟨249, true, (57351/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 66, [20, 99, 22, 102, 13], ⟨36, true, (21231/125000)⟩⟩, ⟨.polynomial 5, [105, 20, 13, 103, 75], ⟨68, true, (151953/1000000)⟩⟩, ⟨.polynomial 67, [104, 20, 62, 0, 75], ⟨69, true, (19789/200000)⟩⟩, ⟨.polynomial 87, [19, 31, 108, 99, 73], ⟨27, true, (157141/1000000)⟩⟩, ⟨.polynomial 88, [24, 95, 62, 65, 83], ⟨358, true, (105277/1000000)⟩⟩, ⟨.polynomial 89, [25, 92, 55, 0, 78], ⟨345, true, (65961/500000)⟩⟩, ⟨.polynomial 7, [26, 90, 60, 53, 50], ⟨59, true, (69257/500000)⟩⟩, ⟨.polynomial 9, [24, 96, 101, 99, 78], ⟨146, true, (44773/250000)⟩⟩]
def state53 : List Endpoint := [⟨146, true, (44773/250000)⟩, ⟨59, true, (69257/500000)⟩, ⟨345, true, (65961/500000)⟩, ⟨358, true, (105277/1000000)⟩, ⟨27, true, (157141/1000000)⟩, ⟨69, true, (19789/200000)⟩, ⟨68, true, (151953/1000000)⟩, ⟨36, true, (21231/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 68, [57, 39, 63, 98, 84], ⟨578, true, (140533/1000000)⟩⟩, ⟨.polynomial 12, [58, 97, 20, 99, 85], ⟨579, true, (161577/1000000)⟩⟩, ⟨.polynomial 15, [11, 14, 28, 107, 78], ⟨38, true, (7391/62500)⟩⟩, ⟨.polynomial 18, [108, 13, 17, 15, 79], ⟨138, true, (3729/20000)⟩⟩, ⟨.polynomial 71, [32, 105, 59, 12, 5, 48, 87], ⟨256, true, (147561/1000000)⟩⟩, ⟨.polynomial 72, [63, 106, 115, 20, 117, 66, 93], ⟨456, true, (252153/1000000)⟩⟩, ⟨.polynomial 73, [116, 60, 113, 67, 63, 107, 94], ⟨567, true, (179601/1000000)⟩⟩, ⟨.polynomial 74, [114, 10, 55, 35, 13, 105, 29], ⟨78, true, (171143/1000000)⟩⟩]
def state54 : List Endpoint := [⟨78, true, (171143/1000000)⟩, ⟨567, true, (179601/1000000)⟩, ⟨456, true, (252153/1000000)⟩, ⟨256, true, (147561/1000000)⟩, ⟨138, true, (3729/20000)⟩, ⟨38, true, (7391/62500)⟩, ⟨579, true, (161577/1000000)⟩, ⟨578, true, (140533/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 90, [100, 15, 116, 58, 9, 105, 51], ⟨15, true, (36863/250000)⟩⟩, ⟨.polynomial 75, [67, 48, 104, 39, 29, 107, 90], ⟨347, true, (62411/500000)⟩⟩, ⟨.polynomial 91, [66, 106, 102, 42, 23, 108, 59], ⟨259, true, (10951/50000)⟩⟩, ⟨.polynomial 76, [39, 62, 66, 120, 12, 108, 94], ⟨156, true, (171233/1000000)⟩⟩, ⟨.polynomial 27, [9, 63, 24, 121, 38, 109, 95], ⟨168, true, (6571/50000)⟩⟩, ⟨.polynomial 77, [41, 61, 111, 19, 70, 51, 85], ⟨37, true, (239893/1000000)⟩⟩, ⟨.polynomial 78, [120, 105, 39, 53, 31, 47, 67], ⟨278, true, (41199/250000)⟩⟩, ⟨.polynomial 79, [73, 105, 110, 34, 35, 13, 96], ⟨479, true, (31259/200000)⟩⟩]
def state55 : List Endpoint := [⟨479, true, (31259/200000)⟩, ⟨278, true, (41199/250000)⟩, ⟨37, true, (239893/1000000)⟩, ⟨168, true, (6571/50000)⟩, ⟨156, true, (171233/1000000)⟩, ⟨259, true, (10951/50000)⟩, ⟨347, true, (62411/500000)⟩, ⟨15, true, (36863/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨479, true, (31259/200000)⟩, ⟨278, true, (41199/250000)⟩, ⟨37, true, (239893/1000000)⟩, ⟨168, true, (6571/50000)⟩, ⟨156, true, (171233/1000000)⟩, ⟨259, true, (10951/50000)⟩, ⟨347, true, (62411/500000)⟩, ⟨15, true, (36863/250000)⟩, ⟨78, true, (171143/1000000)⟩, ⟨567, true, (179601/1000000)⟩, ⟨456, true, (252153/1000000)⟩, ⟨256, true, (147561/1000000)⟩, ⟨138, true, (3729/20000)⟩, ⟨38, true, (7391/62500)⟩, ⟨579, true, (161577/1000000)⟩, ⟨578, true, (140533/1000000)⟩, ⟨146, true, (44773/250000)⟩, ⟨59, true, (69257/500000)⟩, ⟨345, true, (65961/500000)⟩, ⟨27, true, (157141/1000000)⟩, ⟨69, true, (19789/200000)⟩, ⟨36, true, (21231/125000)⟩, ⟨26, true, (93397/1000000)⟩, ⟨28, true, (24067/200000)⟩, ⟨189, true, (407731/1000000)⟩, ⟨468, true, (329491/1000000)⟩, ⟨389, true, (75591/250000)⟩, ⟨129, true, (63139/200000)⟩, ⟨246, true, (63853/200000)⟩, ⟨123, true, (334679/1000000)⟩, ⟨235, true, (34939/100000)⟩, ⟨124, true, (28397/40000)⟩, ⟨89, true, (353713/500000)⟩, ⟨58, true, (353713/500000)⟩, ⟨35, true, (187541/250000)⟩, ⟨289, true, (96623/200000)⟩, ⟨367, true, (75157/500000)⟩, ⟨237, true, (16339/100000)⟩, ⟨478, true, (25783/200000)⟩, ⟨378, true, (29091/250000)⟩, ⟨179, true, (221731/1000000)⟩, ⟨679, true, (20409/125000)⟩, ⟨678, true, (13447/125000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨25, false, (11286704747/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 41, 42, 43, 44, 45, 47, 48, 49, 55, 57, 63, 64, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 92, [19, 82, 75], ⟨24, true, (343141/1000000)⟩⟩, ⟨.polynomial 31, [23, 82, 12], ⟨25, true, (166979/500000)⟩⟩, ⟨.polynomial 80, [24, 22, 74], ⟨29, true, (142671/500000)⟩⟩, ⟨.polynomial 93, [60, 24, 84], ⟨356, false, (610903/1000000)⟩⟩, ⟨.polynomial 99, [61, 6, 73], ⟨57, false, (270429/500000)⟩⟩, ⟨.polynomial 32, [26, 85, 73], ⟨13, true, (44481/125000)⟩⟩, ⟨.polynomial 33, [89, 87, 16], ⟨45, true, (438153/1000000)⟩⟩, ⟨.polynomial 81, [89, 15, 45], ⟨48, true, (196529/500000)⟩⟩]
def state56 : List Endpoint := [⟨48, true, (196529/500000)⟩, ⟨45, true, (438153/1000000)⟩, ⟨13, true, (44481/125000)⟩, ⟨57, false, (270429/500000)⟩, ⟨356, false, (610903/1000000)⟩, ⟨29, true, (142671/500000)⟩, ⟨25, true, (166979/500000)⟩, ⟨24, true, (343141/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 36, [89, 86, 17], ⟨57, true, (365601/1000000)⟩⟩, ⟨.polynomial 38, [87, 29, 50], ⟨79, true, (355217/1000000)⟩⟩, ⟨.polynomial 100, [59, 38, 83], ⟨146, false, (224391/500000)⟩⟩, ⟨.polynomial 82, [22, 84, 15], ⟨125, true, (205897/500000)⟩⟩, ⟨.polynomial 43, [81, 79, 26], ⟨359, true, (347577/1000000)⟩⟩, ⟨.polynomial 83, [22, 28, 55], ⟨568, true, (42771/100000)⟩⟩, ⟨.polynomial 45, [4, 73], ⟨279, true, (42643/200000)⟩⟩, ⟨.polynomial 101, [25, 4], ⟨145, true, (28307/200000)⟩⟩]
def state57 : List Endpoint := [⟨145, true, (28307/200000)⟩, ⟨279, true, (42643/200000)⟩, ⟨568, true, (42771/100000)⟩, ⟨359, true, (347577/1000000)⟩, ⟨125, true, (205897/500000)⟩, ⟨146, false, (224391/500000)⟩, ⟨79, true, (355217/1000000)⟩, ⟨57, true, (365601/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 102, [0], ⟨134, false, (171693/200000)⟩⟩, ⟨.polynomial 94, [35], ⟨135, false, (434039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [78, 29, 99, 40, 97, 45, 81], ⟨169, true, (129699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 91, 39, 41, 53, 49, 6], ⟨356, true, (439567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [77, 89, 11, 22, 14, 2], ⟨137, false, (374579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 89, 101, 42, 29, 60, 83], ⟨678, true, (53833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [78, 90, 102, 43, 12, 89, 62], ⟨679, true, (82429/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [76, 33, 104, 106, 22, 21], ⟨26, true, (18709/200000)⟩⟩]
def state58 : List Endpoint := [⟨26, true, (18709/200000)⟩, ⟨679, true, (82429/500000)⟩, ⟨678, true, (53833/500000)⟩, ⟨137, false, (374579/1000000)⟩, ⟨356, true, (439567/1000000)⟩, ⟨169, true, (129699/1000000)⟩, ⟨135, false, (434039/500000)⟩, ⟨134, false, (171693/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [77, 34, 105, 107, 16, 57], ⟨68, true, (152039/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [20, 34, 103, 106, 59, 27], ⟨36, true, (170239/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [21, 35, 104, 107, 111, 56, 63], ⟨236, true, (149189/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [22, 36, 105, 108, 81, 14, 94], ⟨369, false, (469649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [80, 14, 3, 109, 45, 60], ⟨69, true, (9919/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 44, 37, 20, 108, 92, 53], ⟨179, true, (44883/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,8, false⟩, [74, 7, 1, 108, 53, 31, 65], ⟨268, true, (91659/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [79, 12, 103, 104, 107, 43, 57], ⟨368, true, (149221/1000000)⟩⟩]
def state59 : List Endpoint := [⟨368, true, (149221/1000000)⟩, ⟨268, true, (91659/500000)⟩, ⟨179, true, (44883/200000)⟩, ⟨69, true, (9919/100000)⟩, ⟨369, false, (469649/1000000)⟩, ⟨236, true, (149189/1000000)⟩, ⟨36, true, (170239/1000000)⟩, ⟨68, true, (152039/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [78, 32, 99, 38, 117, 31, 29], ⟨27, true, (157321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [79, 33, 100, 39, 62, 64, 60], ⟨127, true, (369619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [80, 34, 101, 40, 7, 62, 106], ⟨267, true, (133581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [81, 35, 102, 41, 103, 51, 16], ⟨167, true, (110127/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 45, 72, 105, 106, 102, 61], ⟨478, true, (129001/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [82, 99, 52, 101, 67, 66, 113], ⟨237, true, (82053/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [83, 100, 53, 102, 18, 106, 6], ⟨367, true, (150493/1000000)⟩⟩, ⟨.polynomial 47, [71, 98], ⟨289, true, (96649/200000)⟩⟩]
def state60 : List Endpoint := [⟨289, true, (96649/200000)⟩, ⟨367, true, (150493/1000000)⟩, ⟨237, true, (82053/500000)⟩, ⟨478, true, (129001/1000000)⟩, ⟨167, true, (110127/1000000)⟩, ⟨267, true, (133581/1000000)⟩, ⟨127, true, (369619/1000000)⟩, ⟨27, true, (157321/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨289, true, (96649/200000)⟩, ⟨367, true, (150493/1000000)⟩, ⟨237, true, (82053/500000)⟩, ⟨478, true, (129001/1000000)⟩, ⟨167, true, (110127/1000000)⟩, ⟨267, true, (133581/1000000)⟩, ⟨127, true, (369619/1000000)⟩, ⟨27, true, (157321/1000000)⟩, ⟨368, true, (149221/1000000)⟩, ⟨268, true, (91659/500000)⟩, ⟨179, true, (44883/200000)⟩, ⟨69, true, (9919/100000)⟩, ⟨369, false, (469649/1000000)⟩, ⟨236, true, (149189/1000000)⟩, ⟨36, true, (170239/1000000)⟩, ⟨26, true, (18709/200000)⟩, ⟨679, true, (82429/500000)⟩, ⟨678, true, (53833/500000)⟩, ⟨137, false, (374579/1000000)⟩, ⟨356, true, (439567/1000000)⟩, ⟨169, true, (129699/1000000)⟩, ⟨135, false, (434039/500000)⟩, ⟨134, false, (171693/200000)⟩, ⟨279, true, (42643/200000)⟩, ⟨359, true, (347577/1000000)⟩, ⟨125, true, (205897/500000)⟩, ⟨57, true, (365601/1000000)⟩, ⟨45, true, (438153/1000000)⟩, ⟨57, false, (270429/500000)⟩, ⟨479, true, (31259/200000)⟩, ⟨37, true, (239893/1000000)⟩, ⟨168, true, (6571/50000)⟩, ⟨259, true, (10951/50000)⟩, ⟨15, true, (36863/250000)⟩, ⟨78, true, (171143/1000000)⟩, ⟨256, true, (147561/1000000)⟩, ⟨38, true, (7391/62500)⟩, ⟨59, true, (69257/500000)⟩, ⟨345, true, (65961/500000)⟩, ⟨389, true, (75591/250000)⟩, ⟨378, true, (29091/250000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 31, 33, 35, 40, 42, 43, 45, 47, 48, 51, 53, 57, 58, 66, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 49, [75, 1], ⟨35, true, (750343/1000000)⟩⟩, ⟨.polynomial 50, [76, 18], ⟨58, true, (176879/250000)⟩⟩, ⟨.polynomial 51, [77, 19], ⟨89, true, (176879/250000)⟩⟩, ⟨.polynomial 52, [65, 7], ⟨124, true, (709977/1000000)⟩⟩, ⟨.polynomial 53, [11, 83, 76], ⟨24, true, (343321/1000000)⟩⟩, ⟨.polynomial 97, [20, 83, 40], ⟨25, true, (167053/500000)⟩⟩, ⟨.polynomial 103, [61, 20, 84], ⟨356, false, (38157/62500)⟩⟩, ⟨.polynomial 54, [86, 41, 10], ⟨48, true, (49143/125000)⟩⟩]
def state61 : List Endpoint := [⟨48, true, (49143/125000)⟩, ⟨356, false, (38157/62500)⟩, ⟨25, true, (167053/500000)⟩, ⟨24, true, (343321/1000000)⟩, ⟨124, true, (709977/1000000)⟩, ⟨89, true, (176879/250000)⟩, ⟨58, true, (176879/250000)⟩, ⟨35, true, (750343/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 57, [83, 19, 24], ⟨79, true, (44631/125000)⟩⟩, ⟨.polynomial 58, [11, 80, 75], ⟨235, true, (175053/500000)⟩⟩, ⟨.polynomial 59, [23, 80, 75], ⟨123, true, (335189/1000000)⟩⟩, ⟨.polynomial 60, [83, 16, 73], ⟨246, true, (319581/1000000)⟩⟩, ⟨.polynomial 96, [84, 35, 41], ⟨249, true, (46251/100000)⟩⟩, ⟨.polynomial 85, [83, 22, 44], ⟨128, true, (203869/500000)⟩⟩, ⟨.polynomial 61, [84, 83, 34], ⟨129, true, (315699/1000000)⟩⟩, ⟨.polynomial 64, [77, 18, 32], ⟨468, true, (329667/1000000)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (329667/1000000)⟩, ⟨129, true, (315699/1000000)⟩, ⟨128, true, (203869/500000)⟩, ⟨249, true, (46251/100000)⟩, ⟨246, true, (319581/1000000)⟩, ⟨123, true, (335189/1000000)⟩, ⟨235, true, (175053/500000)⟩, ⟨79, true, (44631/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 65, [75, 26, 74], ⟨189, true, (82083/200000)⟩⟩, ⟨.polynomial 86, [99, 15, 11, 53, 72], ⟨28, true, (4821/40000)⟩⟩, ⟨.polynomial 98, [13, 96, 12, 98, 69], ⟨26, true, (93591/1000000)⟩⟩, ⟨.polynomial 66, [18, 94, 49, 97, 47], ⟨36, true, (17027/100000)⟩⟩, ⟨.polynomial 5, [100, 18, 12, 98, 71], ⟨68, true, (152063/1000000)⟩⟩, ⟨.polynomial 67, [99, 18, 58, 0, 71], ⟨69, true, (99203/1000000)⟩⟩, ⟨.polynomial 87, [17, 28, 103, 94, 69], ⟨27, true, (157421/1000000)⟩⟩, ⟨.polynomial 88, [22, 90, 59, 61, 79], ⟨358, true, (21087/200000)⟩⟩]
def state63 : List Endpoint := [⟨358, true, (21087/200000)⟩, ⟨27, true, (157421/1000000)⟩, ⟨69, true, (99203/1000000)⟩, ⟨68, true, (152063/1000000)⟩, ⟨36, true, (17027/100000)⟩, ⟨26, true, (93591/1000000)⟩, ⟨28, true, (4821/40000)⟩, ⟨189, true, (82083/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 89, [23, 87, 51, 0, 74], ⟨345, true, (132457/1000000)⟩⟩, ⟨.polynomial 7, [24, 85, 58, 49, 46], ⟨59, true, (69713/500000)⟩⟩, ⟨.polynomial 9, [22, 91, 96, 94, 74], ⟨146, true, (179099/1000000)⟩⟩, ⟨.polynomial 68, [53, 67, 61, 93, 80], ⟨578, true, (35363/250000)⟩⟩, ⟨.polynomial 12, [54, 92, 19, 94, 81], ⟨579, true, (162617/1000000)⟩⟩, ⟨.polynomial 15, [11, 68, 26, 102, 74], ⟨38, true, (29583/250000)⟩⟩, ⟨.polynomial 18, [103, 13, 16, 69, 75], ⟨138, true, (11679/62500)⟩⟩, ⟨.polynomial 71, [30, 100, 55, 12, 5, 44, 83], ⟨256, true, (148099/1000000)⟩⟩]
def state64 : List Endpoint := [⟨256, true, (148099/1000000)⟩, ⟨138, true, (11679/62500)⟩, ⟨38, true, (29583/250000)⟩, ⟨579, true, (162617/1000000)⟩, ⟨578, true, (35363/250000)⟩, ⟨146, true, (179099/1000000)⟩, ⟨59, true, (69713/500000)⟩, ⟨345, true, (132457/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 72, [59, 101, 110, 19, 112, 64, 89], ⟨456, true, (254627/1000000)⟩⟩, ⟨.polynomial 73, [111, 56, 108, 65, 59, 102, 90], ⟨567, true, (36287/200000)⟩⟩, ⟨.polynomial 74, [109, 10, 51, 33, 13, 100, 27], ⟨78, true, (3431/20000)⟩⟩, ⟨.polynomial 90, [95, 15, 111, 54, 9, 100, 47], ⟨15, true, (148369/1000000)⟩⟩, ⟨.polynomial 75, [63, 76, 99, 66, 28, 102, 86], ⟨347, true, (125467/1000000)⟩⟩, ⟨.polynomial 91, [62, 101, 97, 39, 22, 103, 55], ⟨259, true, (44273/200000)⟩⟩, ⟨.polynomial 76, [37, 58, 62, 115, 12, 103, 90], ⟨156, true, (85777/500000)⟩⟩, ⟨.polynomial 27, [9, 59, 78, 116, 36, 104, 91], ⟨168, true, (131443/1000000)⟩⟩]
def state65 : List Endpoint := [⟨168, true, (131443/1000000)⟩, ⟨156, true, (85777/500000)⟩, ⟨259, true, (44273/200000)⟩, ⟨347, true, (125467/1000000)⟩, ⟨15, true, (148369/1000000)⟩, ⟨78, true, (3431/20000)⟩, ⟨567, true, (36287/200000)⟩, ⟨456, true, (254627/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨168, true, (131443/1000000)⟩, ⟨156, true, (85777/500000)⟩, ⟨259, true, (44273/200000)⟩, ⟨347, true, (125467/1000000)⟩, ⟨15, true, (148369/1000000)⟩, ⟨78, true, (3431/20000)⟩, ⟨567, true, (36287/200000)⟩, ⟨456, true, (254627/1000000)⟩, ⟨256, true, (148099/1000000)⟩, ⟨138, true, (11679/62500)⟩, ⟨38, true, (29583/250000)⟩, ⟨579, true, (162617/1000000)⟩, ⟨578, true, (35363/250000)⟩, ⟨146, true, (179099/1000000)⟩, ⟨59, true, (69713/500000)⟩, ⟨345, true, (132457/1000000)⟩, ⟨27, true, (157421/1000000)⟩, ⟨69, true, (99203/1000000)⟩, ⟨68, true, (152063/1000000)⟩, ⟨36, true, (17027/100000)⟩, ⟨26, true, (93591/1000000)⟩, ⟨28, true, (4821/40000)⟩, ⟨189, true, (82083/200000)⟩, ⟨468, true, (329667/1000000)⟩, ⟨129, true, (315699/1000000)⟩, ⟨246, true, (319581/1000000)⟩, ⟨123, true, (335189/1000000)⟩, ⟨235, true, (175053/500000)⟩, ⟨79, true, (44631/125000)⟩, ⟨48, true, (49143/125000)⟩, ⟨124, true, (709977/1000000)⟩, ⟨89, true, (176879/250000)⟩, ⟨58, true, (176879/250000)⟩, ⟨35, true, (750343/1000000)⟩, ⟨289, true, (96649/200000)⟩, ⟨367, true, (150493/1000000)⟩, ⟨237, true, (82053/500000)⟩, ⟨478, true, (129001/1000000)⟩, ⟨368, true, (149221/1000000)⟩, ⟨179, true, (44883/200000)⟩, ⟨679, true, (82429/500000)⟩, ⟨678, true, (53833/500000)⟩, ⟨169, true, (129699/1000000)⟩, ⟨134, false, (171693/200000)⟩, ⟨57, true, (365601/1000000)⟩, ⟨45, true, (438153/1000000)⟩, ⟨389, true, (75591/250000)⟩, ⟨378, true, (29091/250000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨124, false, (861047/1000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 48, 50, 56, 57, 60, 62, 66, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 77, [33, 41, 73, 18, 44, 38, 48], ⟨37, true, (24079/100000)⟩⟩, ⟨.polynomial 78, [82, 67, 31, 48, 27, 38, 44], ⟨278, true, (10333/62500)⟩⟩, ⟨.polynomial 79, [47, 67, 72, 30, 31, 13, 59], ⟨479, true, (157477/1000000)⟩⟩, ⟨.polynomial 92, [19, 89, 82], ⟨24, true, (343421/1000000)⟩⟩, ⟨.polynomial 31, [24, 89, 12], ⟨25, true, (33469/100000)⟩⟩, ⟨.polynomial 80, [25, 22, 81], ⟨29, true, (142897/500000)⟩⟩, ⟨.polynomial 93, [68, 25, 91], ⟨356, false, (610481/1000000)⟩⟩, ⟨.polynomial 99, [69, 6, 80], ⟨57, false, (539961/1000000)⟩⟩]
def state66 : List Endpoint := [⟨57, false, (539961/1000000)⟩, ⟨356, false, (610481/1000000)⟩, ⟨29, true, (142897/500000)⟩, ⟨25, true, (33469/100000)⟩, ⟨24, true, (343421/1000000)⟩, ⟨479, true, (157477/1000000)⟩, ⟨278, true, (10333/62500)⟩, ⟨37, true, (24079/100000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 32, [27, 92, 80], ⟨13, true, (35627/100000)⟩⟩, ⟨.polynomial 33, [96, 94, 16], ⟨45, true, (440627/1000000)⟩⟩, ⟨.polynomial 81, [96, 15, 47], ⟨48, true, (393551/1000000)⟩⟩, ⟨.polynomial 36, [96, 93, 17], ⟨57, true, (73487/200000)⟩⟩, ⟨.polynomial 38, [94, 29, 52], ⟨79, true, (357061/1000000)⟩⟩, ⟨.polynomial 100, [67, 38, 90], ⟨146, false, (224233/500000)⟩⟩, ⟨.polynomial 82, [22, 91, 15], ⟨125, true, (412653/1000000)⟩⟩, ⟨.polynomial 43, [88, 86, 26], ⟨359, true, (348617/1000000)⟩⟩]
def state67 : List Endpoint := [⟨359, true, (348617/1000000)⟩, ⟨125, true, (412653/1000000)⟩, ⟨146, false, (224233/500000)⟩, ⟨79, true, (357061/1000000)⟩, ⟨57, true, (73487/200000)⟩, ⟨48, true, (393551/1000000)⟩, ⟨45, true, (440627/1000000)⟩, ⟨13, true, (35627/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 83, [22, 28, 57], ⟨568, true, (430553/1000000)⟩⟩, ⟨.polynomial 45, [4, 81], ⟨279, true, (107161/500000)⟩⟩, ⟨.polynomial 101, [25, 4], ⟨145, true, (71501/500000)⟩⟩, ⟨.polynomial 102, [0], ⟨134, false, (428499/500000)⟩⟩, ⟨.polynomial 94, [35], ⟨135, false, (867543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 97, 38, 41, 54, 48, 5], ⟨356, true, (220167/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [84, 95, 10, 21, 13, 1], ⟨137, false, (372459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 95, 107, 42, 28, 70, 89], ⟨678, true, (4309/40000)⟩⟩]
def state68 : List Endpoint := [⟨678, true, (4309/40000)⟩, ⟨137, false, (372459/1000000)⟩, ⟨356, true, (220167/500000)⟩, ⟨135, false, (867543/1000000)⟩, ⟨134, false, (428499/500000)⟩, ⟨145, true, (71501/500000)⟩, ⟨279, true, (107161/500000)⟩, ⟨568, true, (430553/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 96, 108, 43, 11, 95, 63], ⟨679, true, (165919/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [83, 32, 110, 112, 21, 20], ⟨26, true, (18737/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [84, 33, 111, 113, 15, 58], ⟨68, true, (3803/25000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [19, 33, 109, 112, 60, 26], ⟨36, true, (170707/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [20, 34, 110, 113, 117, 55, 64], ⟨236, true, (149529/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [21, 35, 111, 114, 88, 13, 100], ⟨369, false, (46887/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [87, 13, 3, 115, 44, 61], ⟨69, true, (99371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [88, 43, 36, 19, 114, 98, 53], ⟨179, true, (1131/5000)⟩⟩]
def state69 : List Endpoint := [⟨179, true, (1131/5000)⟩, ⟨69, true, (99371/1000000)⟩, ⟨369, false, (46887/100000)⟩, ⟨236, true, (149529/1000000)⟩, ⟨36, true, (170707/1000000)⟩, ⟨68, true, (3803/25000)⟩, ⟨26, true, (18737/200000)⟩, ⟨679, true, (165919/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨179, true, (1131/5000)⟩, ⟨69, true, (99371/1000000)⟩, ⟨369, false, (46887/100000)⟩, ⟨236, true, (149529/1000000)⟩, ⟨36, true, (170707/1000000)⟩, ⟨68, true, (3803/25000)⟩, ⟨26, true, (18737/200000)⟩, ⟨679, true, (165919/1000000)⟩, ⟨678, true, (4309/40000)⟩, ⟨137, false, (372459/1000000)⟩, ⟨356, true, (220167/500000)⟩, ⟨135, false, (867543/1000000)⟩, ⟨134, false, (428499/500000)⟩, ⟨279, true, (107161/500000)⟩, ⟨359, true, (348617/1000000)⟩, ⟨125, true, (412653/1000000)⟩, ⟨57, true, (73487/200000)⟩, ⟨45, true, (440627/1000000)⟩, ⟨57, false, (539961/1000000)⟩, ⟨356, false, (610481/1000000)⟩, ⟨29, true, (142897/500000)⟩, ⟨24, true, (343421/1000000)⟩, ⟨479, true, (157477/1000000)⟩, ⟨278, true, (10333/62500)⟩, ⟨37, true, (24079/100000)⟩, ⟨168, true, (131443/1000000)⟩, ⟨259, true, (44273/200000)⟩, ⟨347, true, (125467/1000000)⟩, ⟨15, true, (148369/1000000)⟩, ⟨78, true, (3431/20000)⟩, ⟨567, true, (36287/200000)⟩, ⟨256, true, (148099/1000000)⟩, ⟨138, true, (11679/62500)⟩, ⟨38, true, (29583/250000)⟩, ⟨578, true, (35363/250000)⟩, ⟨146, true, (179099/1000000)⟩, ⟨59, true, (69713/500000)⟩, ⟨345, true, (132457/1000000)⟩, ⟨28, true, (4821/40000)⟩, ⟨468, true, (329667/1000000)⟩, ⟨129, true, (315699/1000000)⟩, ⟨123, true, (335189/1000000)⟩, ⟨235, true, (175053/500000)⟩, ⟨89, true, (176879/250000)⟩, ⟨289, true, (96649/200000)⟩, ⟨367, true, (150493/1000000)⟩, ⟨169, true, (129699/1000000)⟩, ⟨389, true, (75591/250000)⟩, ⟨378, true, (29091/250000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (516205498799/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 22, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 44, 45, 46, 47, 53, 55, 56, 58, 59, 63, 66, 67, 74, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,8, false⟩, [50, 7, 1, 82, 38, 23, 44], ⟨268, true, (183569/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [55, 47, 77, 78, 81, 33, 48], ⟨368, true, (74649/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [54, 24, 73, 29, 91, 23, 22], ⟨27, true, (78801/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 25, 74, 30, 75, 38, 49], ⟨167, true, (1377/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [23, 34, 49, 77, 78, 74, 43], ⟨478, true, (129053/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [56, 71, 39, 73, 47, 46, 85], ⟨237, true, (3291/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 72, 40, 74, 16, 78, 4], ⟨367, true, (75303/500000)⟩⟩, ⟨.polynomial 47, [50, 71], ⟨289, true, (483307/1000000)⟩⟩]
def state70 : List Endpoint := [⟨289, true, (483307/1000000)⟩, ⟨367, true, (75303/500000)⟩, ⟨237, true, (3291/20000)⟩, ⟨478, true, (129053/1000000)⟩, ⟨167, true, (1377/12500)⟩, ⟨27, true, (78801/500000)⟩, ⟨368, true, (74649/500000)⟩, ⟨268, true, (183569/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 49, [90, 1], ⟨35, true, (93807/125000)⟩⟩, ⟨.polynomial 50, [91, 17], ⟨58, true, (28303/40000)⟩⟩, ⟨.polynomial 51, [92, 18], ⟨89, true, (28303/40000)⟩⟩, ⟨.polynomial 52, [80, 7], ⟨124, true, (71001/100000)⟩⟩, ⟨.polynomial 53, [9, 98, 91], ⟨24, true, (171801/500000)⟩⟩, ⟨.polynomial 97, [19, 98, 44], ⟨25, true, (5231/15625)⟩⟩, ⟨.polynomial 103, [76, 18, 99], ⟨356, false, (152511/250000)⟩⟩, ⟨.polynomial 54, [101, 44, 10], ⟨48, true, (393603/1000000)⟩⟩]
def state71 : List Endpoint := [⟨48, true, (393603/1000000)⟩, ⟨356, false, (152511/250000)⟩, ⟨25, true, (5231/15625)⟩, ⟨24, true, (171801/500000)⟩, ⟨124, true, (71001/100000)⟩, ⟨89, true, (28303/40000)⟩, ⟨58, true, (28303/40000)⟩, ⟨35, true, (93807/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 56, [100, 21, 41], ⟨18, true, (376563/1000000)⟩⟩, ⟨.polynomial 57, [99, 18, 24], ⟨79, true, (35829/100000)⟩⟩, ⟨.polynomial 58, [12, 96, 91], ⟨235, true, (7011/20000)⟩⟩, ⟨.polynomial 59, [22, 96, 91], ⟨123, true, (335529/1000000)⟩⟩, ⟨.polynomial 96, [99, 33, 42], ⟨249, true, (464799/1000000)⟩⟩, ⟨.polynomial 85, [98, 20, 46], ⟨128, true, (102003/250000)⟩⟩, ⟨.polynomial 64, [91, 17, 30], ⟨468, true, (164889/500000)⟩⟩, ⟨.polynomial 65, [89, 23, 88], ⟨189, true, (2061/5000)⟩⟩]
def state72 : List Endpoint := [⟨189, true, (2061/5000)⟩, ⟨468, true, (164889/500000)⟩, ⟨128, true, (102003/250000)⟩, ⟨249, true, (464799/1000000)⟩, ⟨123, true, (335529/1000000)⟩, ⟨235, true, (7011/20000)⟩, ⟨79, true, (35829/100000)⟩, ⟨18, true, (376563/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 86, [113, 14, 10, 57, 86], ⟨28, true, (30163/250000)⟩⟩, ⟨.polynomial 98, [12, 110, 11, 112, 83], ⟨26, true, (93723/1000000)⟩⟩, ⟨.polynomial 66, [17, 108, 50, 111, 44], ⟨36, true, (85363/500000)⟩⟩, ⟨.polynomial 5, [114, 17, 11, 112, 85], ⟨68, true, (30427/200000)⟩⟩, ⟨.polynomial 67, [113, 17, 64, 0, 85], ⟨69, true, (99379/1000000)⟩⟩, ⟨.polynomial 88, [20, 103, 62, 66, 92], ⟨358, true, (105539/1000000)⟩⟩, ⟨.polynomial 89, [21, 100, 47, 0, 87], ⟨345, true, (132819/1000000)⟩⟩, ⟨.polynomial 7, [22, 98, 59, 45, 42], ⟨59, true, (140069/1000000)⟩⟩]
def state73 : List Endpoint := [⟨59, true, (140069/1000000)⟩, ⟨345, true, (132819/1000000)⟩, ⟨358, true, (105539/1000000)⟩, ⟨69, true, (99379/1000000)⟩, ⟨68, true, (30427/200000)⟩, ⟨36, true, (85363/500000)⟩, ⟨26, true, (93723/1000000)⟩, ⟨28, true, (30163/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨59, true, (140069/1000000)⟩, ⟨345, true, (132819/1000000)⟩, ⟨358, true, (105539/1000000)⟩, ⟨69, true, (99379/1000000)⟩, ⟨68, true, (30427/200000)⟩, ⟨36, true, (85363/500000)⟩, ⟨26, true, (93723/1000000)⟩, ⟨28, true, (30163/250000)⟩, ⟨189, true, (2061/5000)⟩, ⟨468, true, (164889/500000)⟩, ⟨128, true, (102003/250000)⟩, ⟨249, true, (464799/1000000)⟩, ⟨123, true, (335529/1000000)⟩, ⟨235, true, (7011/20000)⟩, ⟨79, true, (35829/100000)⟩, ⟨18, true, (376563/1000000)⟩, ⟨48, true, (393603/1000000)⟩, ⟨356, false, (152511/250000)⟩, ⟨24, true, (171801/500000)⟩, ⟨124, true, (71001/100000)⟩, ⟨89, true, (28303/40000)⟩, ⟨58, true, (28303/40000)⟩, ⟨35, true, (93807/125000)⟩, ⟨289, true, (483307/1000000)⟩, ⟨367, true, (75303/500000)⟩, ⟨237, true, (3291/20000)⟩, ⟨478, true, (129053/1000000)⟩, ⟨368, true, (74649/500000)⟩, ⟨179, true, (1131/5000)⟩, ⟨369, false, (46887/100000)⟩, ⟨236, true, (149529/1000000)⟩, ⟨679, true, (165919/1000000)⟩, ⟨678, true, (4309/40000)⟩, ⟨137, false, (372459/1000000)⟩, ⟨356, true, (220167/500000)⟩, ⟨134, false, (428499/500000)⟩, ⟨279, true, (107161/500000)⟩, ⟨359, true, (348617/1000000)⟩, ⟨125, true, (412653/1000000)⟩, ⟨57, true, (73487/200000)⟩, ⟨45, true, (440627/1000000)⟩, ⟨37, true, (24079/100000)⟩, ⟨259, true, (44273/200000)⟩, ⟨78, true, (3431/20000)⟩, ⟨129, true, (315699/1000000)⟩, ⟨169, true, (129699/1000000)⟩, ⟨389, true, (75591/250000)⟩, ⟨378, true, (29091/250000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨39, false, (83128202917/100000000000)⟩, ⟨37, false, (826557248721/2000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (172827001123/1000000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 34, 35, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 56, 58, 61, 72, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 9, [19, 70, 75, 73, 54], ⟨146, true, (5597/31250)⟩⟩, ⟨.polynomial 68, [40, 48, 44, 72, 60], ⟨578, true, (142059/1000000)⟩⟩, ⟨.polynomial 12, [41, 71, 16, 73, 61], ⟨579, true, (163309/1000000)⟩⟩, ⟨.polynomial 15, [10, 49, 23, 81, 55], ⟨38, true, (118383/1000000)⟩⟩, ⟨.polynomial 18, [82, 12, 14, 50, 56], ⟨138, true, (11697/62500)⟩⟩, ⟨.polynomial 71, [27, 79, 42, 11, 5, 35, 63], ⟨256, true, (148457/1000000)⟩⟩, ⟨.polynomial 72, [46, 80, 89, 17, 91, 48, 69], ⟨456, true, (256243/1000000)⟩⟩, ⟨.polynomial 73, [90, 43, 87, 49, 46, 81, 70], ⟨567, true, (182637/1000000)⟩⟩]
def state74 : List Endpoint := [⟨567, true, (182637/1000000)⟩, ⟨456, true, (256243/1000000)⟩, ⟨256, true, (148457/1000000)⟩, ⟨138, true, (11697/62500)⟩, ⟨38, true, (118383/1000000)⟩, ⟨579, true, (163309/1000000)⟩, ⟨578, true, (142059/1000000)⟩, ⟨146, true, (5597/31250)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 74, [88, 10, 40, 30, 12, 79, 25], ⟨78, true, (171801/1000000)⟩⟩, ⟨.polynomial 90, [75, 14, 90, 43, 9, 79, 38], ⟨15, true, (29797/200000)⟩⟩, ⟨.polynomial 75, [50, 57, 78, 51, 26, 81, 66], ⟨347, true, (125939/1000000)⟩⟩, ⟨.polynomial 91, [49, 80, 77, 36, 55, 82, 44], ⟨259, true, (4459/20000)⟩⟩, ⟨.polynomial 104, [27, 9, 20, 51, 93, 10, 67], ⟨157, true, (258299/1000000)⟩⟩, ⟨.polynomial 76, [35, 58, 50, 95, 13, 83, 71], ⟨156, true, (2147/12500)⟩⟩, ⟨.polynomial 27, [10, 59, 60, 96, 34, 84, 72], ⟨168, true, (131457/1000000)⟩⟩, ⟨.polynomial 77, [37, 47, 86, 19, 54, 42, 63], ⟨37, true, (120689/500000)⟩⟩]
def state75 : List Endpoint := [⟨37, true, (120689/500000)⟩, ⟨168, true, (131457/1000000)⟩, ⟨156, true, (2147/12500)⟩, ⟨157, true, (258299/1000000)⟩, ⟨259, true, (4459/20000)⟩, ⟨347, true, (125939/1000000)⟩, ⟨15, true, (29797/200000)⟩, ⟨78, true, (171801/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 78, [95, 81, 35, 63, 28, 42, 51], ⟨278, true, (165687/1000000)⟩⟩, ⟨.polynomial 79, [57, 81, 85, 31, 33, 14, 73], ⟨479, true, (39567/250000)⟩⟩, ⟨.polynomial 31, [24, 101, 12], ⟨25, true, (16759/50000)⟩⟩, ⟨.polynomial 80, [25, 22, 93], ⟨29, true, (143051/500000)⟩⟩, ⟨.polynomial 93, [81, 25, 103], ⟨356, false, (24401/40000)⟩⟩, ⟨.polynomial 99, [82, 5, 92], ⟨57, false, (539373/1000000)⟩⟩, ⟨.polynomial 32, [27, 104, 92], ⟨13, true, (178363/500000)⟩⟩, ⟨.polynomial 33, [108, 106, 16], ⟨45, true, (442243/1000000)⟩⟩]
def state76 : List Endpoint := [⟨45, true, (442243/1000000)⟩, ⟨13, true, (178363/500000)⟩, ⟨57, false, (539373/1000000)⟩, ⟨356, false, (24401/40000)⟩, ⟨29, true, (143051/500000)⟩, ⟨25, true, (16759/50000)⟩, ⟨479, true, (39567/250000)⟩, ⟨278, true, (165687/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 81, [108, 15, 50], ⟨48, true, (196927/500000)⟩⟩, ⟨.polynomial 36, [108, 105, 17], ⟨57, true, (368637/1000000)⟩⟩, ⟨.polynomial 38, [106, 29, 57], ⟨79, true, (179149/500000)⟩⟩, ⟨.polynomial 82, [21, 102, 13], ⟨125, true, (413217/1000000)⟩⟩, ⟨.polynomial 43, [99, 97, 25], ⟨359, true, (349309/1000000)⟩⟩, ⟨.polynomial 83, [21, 27, 61], ⟨568, true, (432421/1000000)⟩⟩, ⟨.polynomial 45, [3, 93], ⟨279, true, (43013/200000)⟩⟩, ⟨.polynomial 94, [32], ⟨135, false, (867181/1000000)⟩⟩]
def state77 : List Endpoint := [⟨135, false, (867181/1000000)⟩, ⟨279, true, (43013/200000)⟩, ⟨568, true, (432421/1000000)⟩, ⟨359, true, (349309/1000000)⟩, ⟨125, true, (413217/1000000)⟩, ⟨79, true, (179149/500000)⟩, ⟨57, true, (368637/1000000)⟩, ⟨48, true, (196927/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨135, false, (867181/1000000)⟩, ⟨279, true, (43013/200000)⟩, ⟨568, true, (432421/1000000)⟩, ⟨359, true, (349309/1000000)⟩, ⟨125, true, (413217/1000000)⟩, ⟨79, true, (179149/500000)⟩, ⟨57, true, (368637/1000000)⟩, ⟨48, true, (196927/500000)⟩, ⟨45, true, (442243/1000000)⟩, ⟨13, true, (178363/500000)⟩, ⟨57, false, (539373/1000000)⟩, ⟨356, false, (24401/40000)⟩, ⟨29, true, (143051/500000)⟩, ⟨25, true, (16759/50000)⟩, ⟨479, true, (39567/250000)⟩, ⟨278, true, (165687/1000000)⟩, ⟨37, true, (120689/500000)⟩, ⟨168, true, (131457/1000000)⟩, ⟨157, true, (258299/1000000)⟩, ⟨259, true, (4459/20000)⟩, ⟨347, true, (125939/1000000)⟩, ⟨15, true, (29797/200000)⟩, ⟨78, true, (171801/1000000)⟩, ⟨567, true, (182637/1000000)⟩, ⟨456, true, (256243/1000000)⟩, ⟨256, true, (148457/1000000)⟩, ⟨138, true, (11697/62500)⟩, ⟨38, true, (118383/1000000)⟩, ⟨578, true, (142059/1000000)⟩, ⟨146, true, (5597/31250)⟩, ⟨59, true, (140069/1000000)⟩, ⟨345, true, (132819/1000000)⟩, ⟨69, true, (99379/1000000)⟩, ⟨36, true, (85363/500000)⟩, ⟨26, true, (93723/1000000)⟩, ⟨28, true, (30163/250000)⟩, ⟨189, true, (2061/5000)⟩, ⟨468, true, (164889/500000)⟩, ⟨123, true, (335529/1000000)⟩, ⟨235, true, (7011/20000)⟩, ⟨24, true, (171801/500000)⟩, ⟨89, true, (28303/40000)⟩, ⟨58, true, (28303/40000)⟩, ⟨35, true, (93807/125000)⟩, ⟨289, true, (483307/1000000)⟩, ⟨367, true, (75303/500000)⟩, ⟨179, true, (1131/5000)⟩, ⟨129, true, (315699/1000000)⟩, ⟨169, true, (129699/1000000)⟩, ⟨389, true, (75591/250000)⟩, ⟨378, true, (29091/250000)⟩, ⟨568, false, (155201/250000)⟩, ⟨79, false, (605689/1000000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 44, 45, 50, 52, 53, 54, 55, 56, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 75, 32, 34, 43, 39, 3], ⟨356, true, (88167/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [63, 73, 7, 17, 63], ⟨37, false, (206057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [64, 74, 8, 18, 11, 2], ⟨137, false, (371047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 74, 85, 36, 25, 53, 69], ⟨678, true, (107761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 75, 86, 37, 9, 74, 50], ⟨679, true, (20833/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [65, 29, 88, 90, 45, 18], ⟨26, true, (46889/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [66, 30, 89, 91, 13, 48], ⟨68, true, (15217/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [17, 30, 87, 90, 50, 23], ⟨36, true, (85507/500000)⟩⟩]
def state78 : List Endpoint := [⟨36, true, (85507/500000)⟩, ⟨68, true, (15217/100000)⟩, ⟨26, true, (46889/500000)⟩, ⟨679, true, (20833/125000)⟩, ⟨678, true, (107761/1000000)⟩, ⟨137, false, (371047/1000000)⟩, ⟨37, false, (206057/500000)⟩, ⟨356, true, (88167/200000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [67, 10, 1, 91, 38, 49], ⟨69, true, (99497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 37, 31, 15, 90, 76, 45], ⟨179, true, (56847/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,8, false⟩, [62, 5, 1, 90, 45, 25, 54], ⟨268, true, (183733/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [67, 59, 86, 87, 90, 37, 60], ⟨368, true, (149351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [66, 26, 82, 32, 99, 52, 24], ⟨27, true, (78901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 27, 83, 33, 84, 42, 61], ⟨167, true, (13773/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [25, 37, 59, 86, 87, 83, 51], ⟨478, true, (129097/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [68, 81, 43, 33, 54, 53, 94], ⟨237, true, (164841/1000000)⟩⟩]
def state79 : List Endpoint := [⟨237, true, (164841/1000000)⟩, ⟨478, true, (129097/1000000)⟩, ⟨167, true, (13773/125000)⟩, ⟨27, true, (78901/500000)⟩, ⟨368, true, (149351/1000000)⟩, ⟨268, true, (183733/1000000)⟩, ⟨179, true, (56847/250000)⟩, ⟨69, true, (99497/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 82, 44, 34, 15, 87, 4], ⟨367, true, (150693/1000000)⟩⟩, ⟨.polynomial 49, [97, 0], ⟨35, true, (750543/1000000)⟩⟩, ⟨.polynomial 50, [98, 14], ⟨58, true, (707611/1000000)⟩⟩, ⟨.polynomial 51, [99, 15], ⟨89, true, (707611/1000000)⟩⟩, ⟨.polynomial 52, [88, 6], ⟨124, true, (355017/500000)⟩⟩, ⟨.polynomial 53, [8, 105, 99], ⟨24, true, (171901/500000)⟩⟩, ⟨.polynomial 97, [16, 105, 47], ⟨25, true, (67047/200000)⟩⟩, ⟨.polynomial 103, [85, 15, 106], ⟨356, false, (609737/1000000)⟩⟩]
def state80 : List Endpoint := [⟨356, false, (609737/1000000)⟩, ⟨25, true, (67047/200000)⟩, ⟨24, true, (171901/500000)⟩, ⟨124, true, (355017/500000)⟩, ⟨89, true, (707611/1000000)⟩, ⟨58, true, (707611/1000000)⟩, ⟨35, true, (750543/1000000)⟩, ⟨367, true, (150693/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨356, false, (609737/1000000)⟩, ⟨25, true, (67047/200000)⟩, ⟨24, true, (171901/500000)⟩, ⟨124, true, (355017/500000)⟩, ⟨89, true, (707611/1000000)⟩, ⟨58, true, (707611/1000000)⟩, ⟨35, true, (750543/1000000)⟩, ⟨367, true, (150693/1000000)⟩, ⟨237, true, (164841/1000000)⟩, ⟨478, true, (129097/1000000)⟩, ⟨368, true, (149351/1000000)⟩, ⟨268, true, (183733/1000000)⟩, ⟨179, true, (56847/250000)⟩, ⟨69, true, (99497/1000000)⟩, ⟨68, true, (15217/100000)⟩, ⟨679, true, (20833/125000)⟩, ⟨678, true, (107761/1000000)⟩, ⟨137, false, (371047/1000000)⟩, ⟨37, false, (206057/500000)⟩, ⟨135, false, (867181/1000000)⟩, ⟨279, true, (43013/200000)⟩, ⟨359, true, (349309/1000000)⟩, ⟨125, true, (413217/1000000)⟩, ⟨57, true, (368637/1000000)⟩, ⟨45, true, (442243/1000000)⟩, ⟨57, false, (539373/1000000)⟩, ⟨479, true, (39567/250000)⟩, ⟨37, true, (120689/500000)⟩, ⟨168, true, (131457/1000000)⟩, ⟨259, true, (4459/20000)⟩, ⟨15, true, (29797/200000)⟩, ⟨78, true, (171801/1000000)⟩, ⟨38, true, (118383/1000000)⟩, ⟨59, true, (140069/1000000)⟩, ⟨345, true, (132819/1000000)⟩, ⟨129, true, (315699/1000000)⟩, ⟨169, true, (129699/1000000)⟩, ⟨389, true, (75591/250000)⟩, ⟨378, true, (29091/250000)⟩, ⟨568, false, (155201/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨289, false, (270005363/312500000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨123, false, (321817177297/500000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (33096047257/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 34, 38, 40, 41, 43, 45, 46, 51, 54, 55, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 54, [71, 31, 9], ⟨48, true, (196949/500000)⟩⟩, ⟨.polynomial 56, [70, 15, 29], ⟨18, true, (376627/1000000)⟩⟩, ⟨.polynomial 57, [69, 15, 17], ⟨79, true, (359161/1000000)⟩⟩, ⟨.polynomial 58, [11, 67, 62], ⟨235, true, (350841/1000000)⟩⟩, ⟨.polynomial 96, [69, 24, 30], ⟨249, true, (466333/1000000)⟩⟩, ⟨.polynomial 85, [68, 16, 33], ⟨128, true, (40819/100000)⟩⟩, ⟨.polynomial 64, [61, 15, 22], ⟨468, true, (164929/500000)⟩⟩, ⟨.polynomial 65, [60, 19, 59], ⟨189, true, (103347/250000)⟩⟩]
def state81 : List Endpoint := [⟨189, true, (103347/250000)⟩, ⟨468, true, (164929/500000)⟩, ⟨128, true, (40819/100000)⟩, ⟨249, true, (466333/1000000)⟩, ⟨235, true, (350841/1000000)⟩, ⟨79, true, (359161/1000000)⟩, ⟨18, true, (376627/1000000)⟩, ⟨48, true, (196949/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 86, [82, 13, 9, 40, 57], ⟨28, true, (3773/31250)⟩⟩, ⟨.polynomial 98, [11, 79, 10, 81, 56], ⟨26, true, (93813/1000000)⟩⟩, ⟨.polynomial 66, [16, 77, 37, 80, 35], ⟨36, true, (171029/1000000)⟩⟩, ⟨.polynomial 5, [83, 16, 10, 81, 58], ⟨68, true, (152181/1000000)⟩⟩, ⟨.polynomial 67, [82, 16, 45, 0, 58], ⟨69, true, (49751/500000)⟩⟩, ⟨.polynomial 88, [19, 73, 45, 47, 63], ⟨358, true, (10561/100000)⟩⟩, ⟨.polynomial 89, [20, 70, 38, 0, 60], ⟨345, true, (133059/1000000)⟩⟩, ⟨.polynomial 7, [21, 69, 45, 36, 34], ⟨59, true, (140503/1000000)⟩⟩]
def state82 : List Endpoint := [⟨59, true, (140503/1000000)⟩, ⟨345, true, (133059/1000000)⟩, ⟨358, true, (10561/100000)⟩, ⟨69, true, (49751/500000)⟩, ⟨68, true, (152181/1000000)⟩, ⟨36, true, (171029/1000000)⟩, ⟨26, true, (93813/1000000)⟩, ⟨28, true, (3773/31250)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 9, [19, 74, 79, 77, 60], ⟨146, true, (44777/250000)⟩⟩, ⟨.polynomial 68, [40, 55, 48, 76, 35], ⟨578, true, (142857/1000000)⟩⟩, ⟨.polynomial 12, [41, 75, 15, 77, 36], ⟨579, true, (164239/1000000)⟩⟩, ⟨.polynomial 15, [10, 56, 23, 85, 61], ⟨38, true, (7401/62500)⟩⟩, ⟨.polynomial 18, [86, 12, 14, 57, 62], ⟨138, true, (93671/500000)⟩⟩, ⟨.polynomial 72, [45, 83, 91, 16, 93, 50, 72], ⟨456, true, (6433/25000)⟩⟩, ⟨.polynomial 73, [92, 42, 89, 51, 45, 84, 73], ⟨567, true, (2293/12500)⟩⟩, ⟨.polynomial 74, [90, 9, 39, 29, 11, 82, 23], ⟨78, true, (34393/200000)⟩⟩]
def state83 : List Endpoint := [⟨78, true, (34393/200000)⟩, ⟨567, true, (2293/12500)⟩, ⟨456, true, (6433/25000)⟩, ⟨138, true, (93671/500000)⟩, ⟨38, true, (7401/62500)⟩, ⟨579, true, (164239/1000000)⟩, ⟨578, true, (142857/1000000)⟩, ⟨146, true, (44777/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 75, [48, 62, 80, 51, 23, 83, 70], ⟨347, true, (15781/125000)⟩⟩, ⟨.polynomial 91, [47, 82, 79, 33, 60, 84, 42], ⟨259, true, (224013/1000000)⟩⟩, ⟨.polynomial 104, [24, 7, 18, 49, 94, 8, 71], ⟨157, true, (129931/500000)⟩⟩, ⟨.polynomial 77, [33, 43, 86, 15, 50, 37, 66], ⟨37, true, (60441/250000)⟩⟩, ⟨.polynomial 79, [52, 80, 84, 25, 27, 9, 74], ⟨479, true, (31801/200000)⟩⟩, ⟨.polynomial 80, [19, 16, 91], ⟨29, true, (57263/200000)⟩⟩, ⟨.polynomial 93, [79, 19, 100], ⟨356, false, (304861/500000)⟩⟩, ⟨.polynomial 99, [80, 3, 90], ⟨57, false, (538987/1000000)⟩⟩]
def state84 : List Endpoint := [⟨57, false, (538987/1000000)⟩, ⟨356, false, (304861/500000)⟩, ⟨29, true, (57263/200000)⟩, ⟨479, true, (31801/200000)⟩, ⟨37, true, (60441/250000)⟩, ⟨157, true, (129931/500000)⟩, ⟨259, true, (224013/1000000)⟩, ⟨347, true, (15781/125000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨57, false, (538987/1000000)⟩, ⟨356, false, (304861/500000)⟩, ⟨29, true, (57263/200000)⟩, ⟨479, true, (31801/200000)⟩, ⟨37, true, (60441/250000)⟩, ⟨157, true, (129931/500000)⟩, ⟨259, true, (224013/1000000)⟩, ⟨347, true, (15781/125000)⟩, ⟨78, true, (34393/200000)⟩, ⟨567, true, (2293/12500)⟩, ⟨456, true, (6433/25000)⟩, ⟨138, true, (93671/500000)⟩, ⟨38, true, (7401/62500)⟩, ⟨579, true, (164239/1000000)⟩, ⟨578, true, (142857/1000000)⟩, ⟨146, true, (44777/250000)⟩, ⟨59, true, (140503/1000000)⟩, ⟨345, true, (133059/1000000)⟩, ⟨69, true, (49751/500000)⟩, ⟨36, true, (171029/1000000)⟩, ⟨26, true, (93813/1000000)⟩, ⟨468, true, (164929/500000)⟩, ⟨235, true, (350841/1000000)⟩, ⟨24, true, (171901/500000)⟩, ⟨89, true, (707611/1000000)⟩, ⟨58, true, (707611/1000000)⟩, ⟨35, true, (750543/1000000)⟩, ⟨367, true, (150693/1000000)⟩, ⟨478, true, (129097/1000000)⟩, ⟨179, true, (56847/250000)⟩, ⟨679, true, (20833/125000)⟩, ⟨678, true, (107761/1000000)⟩, ⟨129, true, (315699/1000000)⟩, ⟨169, true, (129699/1000000)⟩, ⟨389, true, (75591/250000)⟩, ⟨378, true, (29091/250000)⟩, ⟨158, false, (812983247149/1000000000000)⟩, ⟨349, false, (183731873/250000000)⟩, ⟨129, false, (250453265207/500000000000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 25, 28, 34, 36, 37, 38, 39, 41, 44, 47, 48, 67, 68, 69, 70, 72, 73, 75, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 33, [61, 59, 10], ⟨45, true, (11083/25000)⟩⟩, ⟨.polynomial 81, [61, 9, 29], ⟨48, true, (197031/500000)⟩⟩, ⟨.polynomial 36, [61, 59, 11], ⟨57, true, (2309/6250)⟩⟩, ⟨.polynomial 38, [60, 21, 33], ⟨79, true, (179583/500000)⟩⟩, ⟨.polynomial 43, [55, 53, 17], ⟨359, true, (350239/1000000)⟩⟩, ⟨.polynomial 83, [14, 19, 36], ⟨568, true, (217029/500000)⟩⟩, ⟨.polynomial 45, [2, 50], ⟨279, true, (107793/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [51, 60, 25, 27, 33, 29, 2], ⟨356, true, (220709/500000)⟩⟩]
def state85 : List Endpoint := [⟨356, true, (220709/500000)⟩, ⟨279, true, (107793/500000)⟩, ⟨568, true, (217029/500000)⟩, ⟨359, true, (350239/1000000)⟩, ⟨79, true, (179583/500000)⟩, ⟨57, true, (2309/6250)⟩, ⟨48, true, (197031/500000)⟩, ⟨45, true, (11083/25000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [50, 59, 5, 12, 50], ⟨37, false, (411311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [50, 59, 67, 28, 17, 44, 54], ⟨678, true, (21557/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [51, 60, 68, 29, 6, 59, 39], ⟨679, true, (2612/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [51, 21, 70, 72, 9, 36], ⟨68, true, (152203/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [12, 21, 69, 71, 38, 16], ⟨36, true, (85609/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [52, 7, 1, 72, 29, 37], ⟨69, true, (99581/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [52, 47, 67, 68, 70, 25, 48], ⟨368, true, (149387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [52, 18, 64, 22, 78, 38, 17], ⟨27, true, (31589/200000)⟩⟩]
def state86 : List Endpoint := [⟨27, true, (31589/200000)⟩, ⟨368, true, (149387/1000000)⟩, ⟨69, true, (99581/1000000)⟩, ⟨36, true, (85609/500000)⟩, ⟨68, true, (152203/1000000)⟩, ⟨679, true, (2612/15625)⟩, ⟨678, true, (21557/200000)⟩, ⟨37, false, (411311/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 19, 65, 23, 66, 31, 49], ⟨167, true, (551/5000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [18, 26, 44, 68, 69, 65, 38], ⟨478, true, (129127/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [54, 63, 32, 23, 10, 68, 3], ⟨367, true, (943/6250)⟩⟩, ⟨.polynomial 49, [76, 0], ⟨35, true, (75073/100000)⟩⟩, ⟨.polynomial 50, [77, 10], ⟨58, true, (141527/200000)⟩⟩, ⟨.polynomial 51, [78, 11], ⟨89, true, (141527/200000)⟩⟩, ⟨.polynomial 52, [69, 5], ⟨124, true, (14201/20000)⟩⟩, ⟨.polynomial 53, [7, 83, 78], ⟨24, true, (68789/200000)⟩⟩]
def state87 : List Endpoint := [⟨24, true, (68789/200000)⟩, ⟨124, true, (14201/20000)⟩, ⟨89, true, (141527/200000)⟩, ⟨58, true, (141527/200000)⟩, ⟨35, true, (75073/100000)⟩, ⟨367, true, (943/6250)⟩, ⟨478, true, (129127/1000000)⟩, ⟨167, true, (551/5000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨24, true, (68789/200000)⟩, ⟨124, true, (14201/20000)⟩, ⟨89, true, (141527/200000)⟩, ⟨58, true, (141527/200000)⟩, ⟨35, true, (75073/100000)⟩, ⟨478, true, (129127/1000000)⟩, ⟨69, true, (99581/1000000)⟩, ⟨36, true, (85609/500000)⟩, ⟨679, true, (2612/15625)⟩, ⟨678, true, (21557/200000)⟩, ⟨37, false, (411311/1000000)⟩, ⟨279, true, (107793/500000)⟩, ⟨57, true, (2309/6250)⟩, ⟨45, true, (11083/25000)⟩, ⟨57, false, (538987/1000000)⟩, ⟨479, true, (31801/200000)⟩, ⟨37, true, (60441/250000)⟩, ⟨259, true, (224013/1000000)⟩, ⟨78, true, (34393/200000)⟩, ⟨38, true, (7401/62500)⟩, ⟨345, true, (133059/1000000)⟩, ⟨129, true, (315699/1000000)⟩, ⟨389, true, (75591/250000)⟩, ⟨378, true, (29091/250000)⟩, ⟨45, false, (673147287369/1000000000000)⟩, ⟨13, false, (643637315387/1000000000000)⟩, ⟨35, false, (873751/1000000)⟩, ⟨34, false, (161961389923/200000000000)⟩, ⟨29, false, (102238236071/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 6, 10, 11, 13, 14, 15, 17, 21, 23, 24, 27, 28, 30, 32, 36, 41, 56, 58, 59, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 103, [26, 7, 41], ⟨356, false, (609533/1000000)⟩⟩, ⟨.polynomial 54, [43, 19, 6], ⟨48, true, (98523/250000)⟩⟩, ⟨.polynomial 57, [41, 8, 10], ⟨79, true, (359749/1000000)⟩⟩, ⟨.polynomial 96, [40, 14, 18], ⟨249, true, (467591/1000000)⟩⟩, ⟨.polynomial 66, [8, 43, 20, 45, 18], ⟨36, true, (137/800)⟩⟩, ⟨.polynomial 5, [48, 8, 3, 46, 29], ⟨68, true, (152211/1000000)⟩⟩, ⟨.polynomial 88, [10, 40, 25, 26, 33], ⟨358, true, (13209/125000)⟩⟩, ⟨.polynomial 12, [19, 38, 4, 40, 17], ⟨579, true, (82437/500000)⟩⟩]
def state88 : List Endpoint := [⟨579, true, (82437/500000)⟩, ⟨358, true, (13209/125000)⟩, ⟨68, true, (152211/1000000)⟩, ⟨36, true, (137/800)⟩, ⟨249, true, (467591/1000000)⟩, ⟨79, true, (359749/1000000)⟩, ⟨48, true, (98523/250000)⟩, ⟨356, false, (609533/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 72, [21, 43, 49, 4, 51, 25, 36], ⟨456, true, (258093/1000000)⟩⟩, ⟨.polynomial 74, [48, 2, 18, 13, 3, 42, 8], ⟨78, true, (172099/1000000)⟩⟩, ⟨.polynomial 32, [5, 50, 42], ⟨13, true, (1429/4000)⟩⟩, ⟨.polynomial 33, [54, 52, 2], ⟨45, true, (444093/1000000)⟩⟩, ⟨.polynomial 81, [54, 2, 17], ⟨48, true, (197113/500000)⟩⟩, ⟨.polynomial 43, [46, 44, 5], ⟨359, true, (175437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [39, 46, 54, 9, 4, 37, 43], ⟨678, true, (21561/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [39, 6, 56, 58, 2, 18], ⟨68, true, (152229/1000000)⟩⟩]
def state89 : List Endpoint := [⟨68, true, (152229/1000000)⟩, ⟨678, true, (21561/200000)⟩, ⟨359, true, (175437/500000)⟩, ⟨48, true, (197113/500000)⟩, ⟨45, true, (444093/1000000)⟩, ⟨13, true, (1429/4000)⟩, ⟨78, true, (172099/1000000)⟩, ⟨456, true, (258093/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-75073/100000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-1429/4000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-197113/500000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-141527/200000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-14201/20000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-315699/1000000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-75591/250000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-175437/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-152229/1000000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-172099/1000000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,4,6) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[7]), (-1,[3, 6]), (1,[0, 6]), ((-449/1000),[])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-68789/200000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [((555907/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-21561/200000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (75073/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((75073/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (1429/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((1429/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (197113/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((197113/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (141527/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((141527/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (14201/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((14201/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (315699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((315699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (75591/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((75591/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (175437/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((175437/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (152229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((152229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (172099/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((172099/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,4,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (68789/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((68789/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (444093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((444093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (21561/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((21561/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((138571/1000000),(416149/1000000)), ((26969/200000),(152913/500000)), ((668787/1000000),(859207/1000000)), ((260677/500000),(197213/250000)), ((646259/1000000),(859207/1000000)), ((168833/250000),(3313/4000)), ((15341/100000),(33473/100000)), ((174943/500000),(574909/1000000)), ((116537/200000),(768543/1000000)), ((33607/100000),(972471/2000000)), ((847809/1000000),1), ((32077/250000),(13829/40000)), ((12709/40000),(512959/1000000)), ((902407/1000000),1)]

def box0 : Box := [((12441/100000),(226089/500000)), ((126249/1000000),(152913/500000)), ((161987/250000),(873751/1000000)), ((129659/250000),(861047/1000000)), ((516421/1000000),(873751/1000000)), ((321763/500000),(861047/1000000)), ((144489/1000000),(421169/1000000)), ((138071/500000),(306111/500000)), ((62177/125000),(780751/1000000)), ((58901/200000),(972471/2000000)), ((830459/1000000),1), ((12441/100000),(90617/250000)), ((79323/250000),(133097/250000)), ((166409/200000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(161987/250000)⟩, ⟨1,0,false,(226089/500000)⟩, ⟨2,3,true,(129659/250000)⟩, ⟨3,10,true,(40409/50000)⟩, ⟨3,13,true,(166409/200000)⟩, ⟨4,5,true,(321763/500000)⟩, ⟨5,12,true,(79323/250000)⟩, ⟨6,10,true,(830459/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12441/100000),(226089/500000)), ((126249/1000000),(152913/500000)), ((161987/250000),(873751/1000000)), ((129659/250000),(861047/1000000)), ((626667/1000000),(873751/1000000)), ((321763/500000),(104109/125000)), ((144489/1000000),(421169/1000000)), ((276639/1000000),(294353/500000)), ((62177/125000),(777317/1000000)), ((296509/1000000),(972471/2000000)), ((830459/1000000),1), ((12441/100000),(90617/250000)), ((79323/250000),(522877/1000000)), ((219853/250000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(626667/1000000)⟩, ⟨7,12,false,(522877/1000000)⟩, ⟨8,5,false,(104109/125000)⟩, ⟨8,13,true,(219853/250000)⟩, ⟨9,7,false,(294353/500000)⟩, ⟨10,7,true,(276639/1000000)⟩, ⟨11,9,true,(296509/1000000)⟩, ⟨12,8,false,(777317/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12441/100000),(226089/500000)), ((126249/1000000),(152913/500000)), ((161987/250000),(86873/100000)), ((129659/250000),(831351/1000000)), ((626667/1000000),(86873/100000)), ((321763/500000),(104109/125000)), ((148673/1000000),(2763/8000)), ((276639/1000000),(294353/500000)), ((570877/1000000),(777317/1000000)), ((296509/1000000),(972471/2000000)), ((830459/1000000),1), ((12441/100000),(1112/3125)), ((79323/250000),(522877/1000000)), ((219853/250000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(148673/1000000)⟩, ⟨14,6,false,(2763/8000)⟩, ⟨15,8,true,(570877/1000000)⟩, ⟨16,11,false,(1112/3125)⟩, ⟨17,3,false,(104109/125000)⟩, ⟨18,2,false,(86873/100000)⟩, ⟨19,4,false,(86873/100000)⟩, ⟨20,3,false,(831351/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((32303/250000),(226089/500000)), ((33113/250000),(152913/500000)), ((653331/1000000),(86873/100000)), ((129659/250000),(831351/1000000)), ((626667/1000000),(86873/100000)), ((321763/500000),(831351/1000000)), ((148673/1000000),(2763/8000)), ((168951/500000),(294353/500000)), ((570877/1000000),(777317/1000000)), ((296509/1000000),(972471/2000000)), ((830459/1000000),1), ((12441/100000),(1112/3125)), ((79323/250000),(522877/1000000)), ((219853/250000),1)]
def cutGroup3 : List Cut := [⟨21,5,false,(831351/1000000)⟩, ⟨22,1,true,(4111/31250)⟩, ⟨23,2,true,(130391/200000)⟩, ⟨24,7,true,(168951/500000)⟩, ⟨25,0,true,(31539/250000)⟩, ⟨26,0,true,(32303/250000)⟩, ⟨27,1,true,(33113/250000)⟩, ⟨0,2,true,(653331/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((32303/250000),(420119/1000000)), ((33113/250000),(152913/500000)), ((653331/1000000),(172799/200000)), ((129659/250000),(202527/250000)), ((320889/500000),(86873/100000)), ((41623/62500),(831351/1000000)), ((148673/1000000),(2763/8000)), ((168951/500000),(294353/500000)), ((570877/1000000),(777317/1000000)), ((296509/1000000),(972471/2000000)), ((104533/125000),1), ((12631/100000),(1112/3125)), ((317701/1000000),(522877/1000000)), ((219853/250000),1)]
def cutGroup4 : List Cut := [⟨1,0,false,(420119/1000000)⟩, ⟨28,3,false,(202527/250000)⟩, ⟨29,11,true,(12631/100000)⟩, ⟨4,5,true,(41623/62500)⟩, ⟨5,12,true,(317701/1000000)⟩, ⟨30,2,false,(172799/200000)⟩, ⟨6,10,true,(104533/125000)⟩, ⟨7,4,true,(320889/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((32303/250000),(420119/1000000)), ((33113/250000),(152913/500000)), ((653331/1000000),(172799/200000)), ((129659/250000),(202527/250000)), ((320889/500000),(86873/100000)), ((41623/62500),(33249/40000)), ((75913/500000),(2763/8000)), ((168951/500000),(72569/125000)), ((570877/1000000),(777317/1000000)), ((165999/500000),(972471/2000000)), ((104533/125000),1), ((12631/100000),(1112/3125)), ((317701/1000000),(16183/31250)), ((447589/500000),1)]
def cutGroup5 : List Cut := [⟨7,12,false,(16183/31250)⟩, ⟨8,5,false,(33249/40000)⟩, ⟨8,13,true,(447589/500000)⟩, ⟨9,7,false,(72569/125000)⟩, ⟨11,9,true,(59811/200000)⟩, ⟨31,9,true,(75309/250000)⟩, ⟨12,9,true,(165999/500000)⟩, ⟨13,6,true,(75913/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((32303/250000),(420119/1000000)), ((33113/250000),(152913/500000)), ((653331/1000000),(863833/1000000)), ((129659/250000),(202527/250000)), ((320889/500000),(863833/1000000)), ((41623/62500),(33249/40000)), ((75913/500000),(67889/200000)), ((168951/500000),(72569/125000)), ((143729/250000),(386649/500000)), ((165999/500000),(972471/2000000)), ((104533/125000),1), ((15891/125000),(351337/1000000)), ((317701/1000000),(16183/31250)), ((447589/500000),1)]
def cutGroup6 : List Cut := [⟨14,6,false,(67889/200000)⟩, ⟨32,8,false,(386649/500000)⟩, ⟨15,8,true,(143729/250000)⟩, ⟨16,11,false,(351337/1000000)⟩, ⟨33,4,false,(172799/200000)⟩, ⟨34,11,true,(15891/125000)⟩, ⟨18,2,false,(863833/1000000)⟩, ⟨19,4,false,(863833/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((138571/1000000),(416149/1000000)), ((841/6250),(152913/500000)), ((668787/1000000),(863833/1000000)), ((260677/500000),(202527/250000)), ((320889/500000),(863833/1000000)), ((41623/62500),(51857/62500)), ((75913/500000),(67889/200000)), ((172071/500000),(72569/125000)), ((143729/250000),(386649/500000)), ((165999/500000),(972471/2000000)), ((104533/125000),1), ((15891/125000),(351337/1000000)), ((317701/1000000),(16183/31250)), ((447589/500000),1)]
def cutGroup7 : List Cut := [⟨21,5,false,(51857/62500)⟩, ⟨22,1,true,(66381/500000)⟩, ⟨24,7,true,(172071/500000)⟩, ⟨26,0,true,(138571/1000000)⟩, ⟨27,1,true,(841/6250)⟩, ⟨0,2,true,(668787/1000000)⟩, ⟨1,0,false,(416149/1000000)⟩, ⟨2,3,true,(260677/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((138571/1000000),(416149/1000000)), ((841/6250),(152913/500000)), ((668787/1000000),(429687/500000)), ((260677/500000),(197213/250000)), ((646259/1000000),(863833/1000000)), ((168833/250000),(51857/62500)), ((75913/500000),(67889/200000)), ((172071/500000),(72569/125000)), ((143729/250000),(386649/500000)), ((165999/500000),(972471/2000000)), ((847809/1000000),1), ((31881/250000),(351337/1000000)), ((12709/40000),(16183/31250)), ((447589/500000),1)]
def cutGroup8 : List Cut := [⟨28,3,false,(197213/250000)⟩, ⟨29,11,true,(31881/250000)⟩, ⟨4,5,true,(168833/250000)⟩, ⟨5,12,true,(12709/40000)⟩, ⟨30,2,false,(429687/500000)⟩, ⟨30,10,true,(420111/500000)⟩, ⟨6,10,true,(847809/1000000)⟩, ⟨7,4,true,(646259/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((138571/1000000),(416149/1000000)), ((841/6250),(152913/500000)), ((668787/1000000),(429687/500000)), ((260677/500000),(197213/250000)), ((646259/1000000),(863833/1000000)), ((168833/250000),(51857/62500)), ((15341/100000),(33473/100000)), ((172071/500000),(574909/1000000)), ((116537/200000),(768543/1000000)), ((33607/100000),(972471/2000000)), ((847809/1000000),1), ((31881/250000),(351337/1000000)), ((12709/40000),(512959/1000000)), ((902407/1000000),1)]
def cutGroup9 : List Cut := [⟨7,12,false,(512959/1000000)⟩, ⟨8,13,true,(902407/1000000)⟩, ⟨9,7,false,(574909/1000000)⟩, ⟨12,9,true,(33607/100000)⟩, ⟨13,6,true,(15341/100000)⟩, ⟨14,6,false,(33473/100000)⟩, ⟨32,8,false,(768543/1000000)⟩, ⟨15,8,true,(116537/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨16,11,false,(13829/40000)⟩, ⟨33,4,false,(429687/500000)⟩, ⟨34,11,true,(32077/250000)⟩, ⟨18,2,false,(859207/1000000)⟩, ⟨19,4,false,(859207/1000000)⟩, ⟨21,5,false,(3313/4000)⟩, ⟨22,1,true,(26969/200000)⟩, ⟨24,7,true,(174943/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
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
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  exact coordinate_bounds p hbox hs hstate89


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21709917839/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-406451969627/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-494767483553/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-14502594031/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-15571025549/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-36218835751/125000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-89819714269/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2052057043/100000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-298248163583/2000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-5017272657/15625000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-99626671841/1000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-179743747513/1000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-210603067159/2000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11580109101/40000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3044749553/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-160437896337/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((614052041203/1000000000000))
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

def seeds : List Endpoint := [⟨189, false, (37829305251/62500000000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨139, false, (19542957677/31250000000)⟩, ⟨137, false, (815621776677/2000000000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨135, false, (859207/1000000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨134, false, (400950564887/500000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨48, false, (10321/15625)⟩, ⟨14, false, (689679/1000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨37, false, (810427088209/2000000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨34, false, (736378026521/1000000000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (60750691423/400000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (622768977147/2000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (170592106759/1000000000000)⟩, ⟨145, true, (98605656041/500000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (312750968809/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (271516512277/500000000000)⟩, ⟨345, true, (140793/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (101314596441/250000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨249, true, (231515097751/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (63497486223/500000000000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨234, true, (94615584597/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (167499346397/1000000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (457423970071/1000000000000)⟩, ⟨38, true, (52749932727/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (394571294221/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (10737499579/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (37829305251/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((37829305251/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (49667178123/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((49667178123/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (201826200451/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((201826200451/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (19542957677/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((19542957677/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (815621776677/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((815621776677/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (270741/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((270741/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (859207/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((859207/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (76018620103/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((76018620103/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (400950564887/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((400950564887/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (2630281353/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((2630281353/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1909535629/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1909535629/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (601413891/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((601413891/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (82293737669/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((82293737669/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (1199905653/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((1199905653/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (870247041441/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((870247041441/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (10321/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((10321/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (689679/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((689679/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (614052041203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((614052041203/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (101403383549/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((101403383549/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (810427088209/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((810427088209/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (592577024553/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((592577024553/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (859207/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((859207/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (736378026521/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((736378026521/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (392024190817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((392024190817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (105460884927/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((105460884927/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (536114949769/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((536114949769/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (265065633839/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((265065633839/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,7,9) true (60750691423/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 false
              [(-1,[8, 13]), (1,[5, 8]), (1,[9, 12]), (-1,[5, 12])] ((-60750691423/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (622768977147/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-622768977147/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (170592106759/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-170592106759/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (98605656041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-98605656041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (312750968809/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-312750968809/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (81266023/125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-81266023/125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (271516512277/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-271516512277/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (140793/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-140793/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (101314596441/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-101314596441/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (60027404931/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-60027404931/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (231515097751/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-231515097751/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,9) true (327538547127/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-327538547127/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (63497486223/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-63497486223/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (362961/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-362961/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (94615584597/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-94615584597/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (167499346397/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-167499346397/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (457423970071/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-457423970071/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (52749932727/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-52749932727/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (394571294221/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-394571294221/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (10737499579/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-10737499579/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (1,[37, 359]), (-1,[39, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (-1,[357, 139]), (1,[359, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(-1,[236, 59]), (1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 4 6 9
def clause : Clause := [[(-1,[246, 59]), (1,[469, 25]), (-1,[269, 45]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(-1,[126, 59]), (1,[169, 25]), (-1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (-1,[247, 39]), (-1,[47, 239]), (1,[27, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (-1,[467, 239]), (1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (-1,[123, 246]), (1,[236, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (1,[456, 29]), (-1,[56, 249]), (-1,[46, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 7 4 5 6 8
def clause : Clause := [[(-1,[456, 378]), (1,[568, 347]), (-1,[468, 357]), (-1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 9 0 5 6 7
def clause : Clause := [[(-1,[56, 279]), (1,[567, 29]), (-1,[67, 259]), (-1,[57, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (-1,[38, 269]), (1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (1,[38, 279]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.supportPent (5,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,5,1,7⟩
def clause : Clause := [[(-1,[56, 167]), (1,[16, 567]), (-1,[67, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(-1,[356, 169]), (-1,[136, 569]), (1,[369, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 7 9 4 5 6 8
def clause : Clause := [[(-1,[456, 789]), (1,[568, 479]), (-1,[468, 579]), (-1,[458, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    signed_clause hs C79.terms (by
      have h := p.upper_area.2
      norm_num [C79.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (5,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [85, 77, 57], ⟨24, true, (146687/500000)⟩⟩, ⟨.polynomial 1, [79, 75, 39], ⟨45, true, (22287/62500)⟩⟩, ⟨.polynomial 2, [64, 55, 45], ⟨123, true, (156497/500000)⟩⟩, ⟨.polynomial 3, [33, 32, 30], ⟨189, true, (84469/250000)⟩⟩, ⟨.polynomial 4, [92, 69, 88, 85, 22], ⟨28, true, (28961/250000)⟩⟩, ⟨.polynomial 5, [88, 79, 87, 83, 22], ⟨36, true, (164867/1000000)⟩⟩, ⟨.polynomial 6, [84, 78, 82, 80, 23], ⟨68, true, (147363/1000000)⟩⟩, ⟨.polynomial 7, [89, 54, 88, 56, 29], ⟨358, true, (107819/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (107819/1000000)⟩, ⟨68, true, (147363/1000000)⟩, ⟨36, true, (164867/1000000)⟩, ⟨28, true, (28961/250000)⟩, ⟨189, true, (84469/250000)⟩, ⟨123, true, (156497/500000)⟩, ⟨45, true, (22287/62500)⟩, ⟨24, true, (146687/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 49, 88, 53, 13], ⟨37, true, (98879/500000)⟩⟩, ⟨.polynomial 9, [55, 50, 54, 51, 14], ⟨137, true, (1323/8000)⟩⟩, ⟨.polynomial 10, [89, 67, 87, 69, 36], ⟨147, true, (170691/1000000)⟩⟩, ⟨.polynomial 11, [93, 43, 86, 55, 17], ⟨59, true, (32377/250000)⟩⟩, ⟨.polynomial 12, [85, 4, 84, 57, 33], ⟨578, true, (6883/62500)⟩⟩, ⟨.polynomial 13, [72, 56, 66, 61, 26], ⟨146, true, (38351/200000)⟩⟩, ⟨.polynomial 14, [87, 55, 80, 59, 33], ⟨579, true, (25613/200000)⟩⟩, ⟨.polynomial 15, [10, 55, 80, 76, 24], ⟨38, true, (2877/25000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (2877/25000)⟩, ⟨579, true, (25613/200000)⟩, ⟨146, true, (38351/200000)⟩, ⟨578, true, (6883/62500)⟩, ⟨59, true, (32377/250000)⟩, ⟨147, true, (170691/1000000)⟩, ⟨137, true, (1323/8000)⟩, ⟨37, true, (98879/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 43, 81, 46, 16], ⟨78, true, (74751/500000)⟩⟩, ⟨.polynomial 17, [78, 13, 69, 57, 26], ⟨138, true, (34333/200000)⟩⟩, ⟨.polynomial 18, [15, 96, 61, 17, 71, 101, 34], ⟨236, true, (33743/250000)⟩⟩, ⟨.polynomial 19, [0, 7, 69, 101, 79, 93, 44], ⟨369, true, (209811/1000000)⟩⟩, ⟨.polynomial 20, [78, 8, 70, 18, 76, 94, 45], ⟨469, true, (209577/1000000)⟩⟩, ⟨.polynomial 21, [74, 9, 71, 96, 72, 95, 46], ⟨169, true, (1249/12500)⟩⟩, ⟨.polynomial 22, [55, 83, 52, 85, 9, 19, 23], ⟨237, true, (122293/1000000)⟩⟩, ⟨.polynomial 23, [69, 73, 55, 4, 67, 76, 26], ⟨256, true, (158243/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (158243/1000000)⟩, ⟨237, true, (122293/1000000)⟩, ⟨169, true, (1249/12500)⟩, ⟨469, true, (209577/1000000)⟩, ⟨369, true, (209811/1000000)⟩, ⟨236, true, (33743/250000)⟩, ⟨138, true, (34333/200000)⟩, ⟨78, true, (74751/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 67, 98, 72, 102, 70, 44], ⟨456, true, (12161/50000)⟩⟩, ⟨.polynomial 25, [99, 15, 93, 71, 98, 68, 45], ⟨567, true, (171773/1000000)⟩⟩, ⟨.polynomial 26, [94, 68, 92, 69, 93, 16, 46], ⟨679, true, (14853/125000)⟩⟩, ⟨.polynomial 27, [82, 68, 59, 4, 78, 72, 31], ⟨259, true, (100513/500000)⟩⟩, ⟨.polynomial 28, [27, 69, 85, 108, 105, 88, 35], ⟨27, true, (82451/500000)⟩⟩, ⟨.polynomial 29, [87, 70, 64, 89, 86, 9, 36], ⟨267, true, (62419/500000)⟩⟩, ⟨.polynomial 30, [14, 8, 70, 101, 95, 73, 48], ⟨168, true, (3143/25000)⟩⟩, ⟨.polynomial 31, [2, 108, 88], ⟨24, true, (175451/500000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (175451/500000)⟩, ⟨168, true, (3143/25000)⟩, ⟨267, true, (62419/500000)⟩, ⟨27, true, (82451/500000)⟩, ⟨259, true, (100513/500000)⟩, ⟨679, true, (14853/125000)⟩, ⟨567, true, (171773/1000000)⟩, ⟨456, true, (12161/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [118, 106, 8], ⟨25, true, (344243/1000000)⟩⟩, ⟨.polynomial 33, [27, 104, 76], ⟨13, true, (350867/1000000)⟩⟩, ⟨.polynomial 34, [112, 108, 9], ⟨45, true, (21461/50000)⟩⟩, ⟨.polynomial 35, [113, 106, 21], ⟨14, true, (75551/200000)⟩⟩, ⟨.polynomial 36, [114, 103, 15], ⟨49, true, (395577/1000000)⟩⟩, ⟨.polynomial 37, [111, 105, 11], ⟨57, true, (357773/1000000)⟩⟩, ⟨.polynomial 38, [109, 31, 7], ⟨18, true, (366083/1000000)⟩⟩, ⟨.polynomial 39, [107, 106, 12], ⟨79, true, (38103/125000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (38103/125000)⟩, ⟨18, true, (366083/1000000)⟩, ⟨57, true, (357773/1000000)⟩, ⟨49, true, (395577/1000000)⟩, ⟨14, true, (75551/200000)⟩, ⟨45, true, (21461/50000)⟩, ⟨13, true, (350867/1000000)⟩, ⟨25, true, (344243/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [21, 93, 83], ⟨123, true, (80243/250000)⟩⟩, ⟨.polynomial 41, [53, 98, 30], ⟨127, false, (559247/1000000)⟩⟩, ⟨.polynomial 42, [99, 12, 77], ⟨246, true, (155419/500000)⟩⟩, ⟨.polynomial 43, [96, 13, 74], ⟨127, true, (155419/500000)⟩⟩, ⟨.polynomial 44, [97, 94, 22], ⟨129, true, (1787/6250)⟩⟩, ⟨.polynomial 45, [90, 86, 30], ⟨359, true, (62813/200000)⟩⟩, ⟨.polynomial 46, [20, 33, 74], ⟨568, true, (374901/1000000)⟩⟩, ⟨.polynomial 47, [15, 62], ⟨28, true, (124327/1000000)⟩⟩]
def state5 : List Endpoint := [⟨28, true, (124327/1000000)⟩, ⟨568, true, (374901/1000000)⟩, ⟨359, true, (62813/200000)⟩, ⟨129, true, (1787/6250)⟩, ⟨127, true, (155419/500000)⟩, ⟨246, true, (155419/500000)⟩, ⟨127, false, (559247/1000000)⟩, ⟨123, true, (80243/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨28, true, (124327/1000000)⟩, ⟨568, true, (374901/1000000)⟩, ⟨359, true, (62813/200000)⟩, ⟨129, true, (1787/6250)⟩, ⟨127, true, (155419/500000)⟩, ⟨246, true, (155419/500000)⟩, ⟨127, false, (559247/1000000)⟩, ⟨123, true, (80243/250000)⟩, ⟨79, true, (38103/125000)⟩, ⟨18, true, (366083/1000000)⟩, ⟨57, true, (357773/1000000)⟩, ⟨49, true, (395577/1000000)⟩, ⟨14, true, (75551/200000)⟩, ⟨45, true, (21461/50000)⟩, ⟨13, true, (350867/1000000)⟩, ⟨25, true, (344243/1000000)⟩, ⟨24, true, (175451/500000)⟩, ⟨27, true, (82451/500000)⟩, ⟨259, true, (100513/500000)⟩, ⟨567, true, (171773/1000000)⟩, ⟨456, true, (12161/50000)⟩, ⟨256, true, (158243/1000000)⟩, ⟨369, true, (209811/1000000)⟩, ⟨138, true, (34333/200000)⟩, ⟨78, true, (74751/500000)⟩, ⟨38, true, (2877/25000)⟩, ⟨146, true, (38351/200000)⟩, ⟨59, true, (32377/250000)⟩, ⟨137, true, (1323/8000)⟩, ⟨37, true, (98879/500000)⟩, ⟨36, true, (164867/1000000)⟩, ⟨189, true, (84469/250000)⟩, ⟨189, false, (37829305251/62500000000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨139, false, (19542957677/31250000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨135, false, (859207/1000000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨134, false, (400950564887/500000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨37, false, (810427088209/2000000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (622768977147/2000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (98605656041/500000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (312750968809/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (271516512277/500000000000)⟩, ⟨345, true, (140793/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (101314596441/250000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨249, true, (231515097751/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨234, true, (94615584597/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (167499346397/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 28, 30, 31, 32, 34, 36, 38, 39, 42, 44, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120, 122, 123, 125, 126, 130, 132, 134, 135, 136] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [8, 51], ⟨279, true, (47003/250000)⟩⟩, ⟨.polynomial 49, [8, 7], ⟨237, true, (29101/200000)⟩⟩, ⟨.polynomial 50, [66, 38], ⟨358, true, (131323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [57, 82, 96, 20, 56, 49], ⟨57, false, (246329/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [58, 83, 97, 21, 102, 47], ⟨127, false, (51789/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [59, 84, 98, 22, 30, 87, 75], ⟨378, true, (96873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [60, 85, 99, 23, 18, 86], ⟨147, true, (11751/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [61, 86, 100, 24, 18, 85], ⟨479, true, (150623/1000000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (150623/1000000)⟩, ⟨147, true, (11751/62500)⟩, ⟨378, true, (96873/1000000)⟩, ⟨127, false, (51789/100000)⟩, ⟨57, false, (246329/500000)⟩, ⟨358, true, (131323/1000000)⟩, ⟨237, true, (29101/200000)⟩, ⟨279, true, (47003/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [61, 29, 99, 105, 96, 11, 65], ⟨169, true, (25293/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [60, 82, 95, 106, 104, 92, 11], ⟨356, true, (103949/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [61, 83, 96, 107, 39, 8, 75], ⟨367, true, (130307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [61, 79, 21, 40, 25, 48], ⟨137, false, (370457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [62, 80, 22, 41, 102, 9], ⟨578, true, (649/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 81, 23, 42, 101, 79, 70], ⟨179, true, (23063/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 81, 103, 44, 38, 8, 70], ⟨678, true, (4099/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 82, 104, 45, 23, 80, 1], ⟨679, true, (75851/500000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (75851/500000)⟩, ⟨678, true, (4099/40000)⟩, ⟨179, true, (23063/125000)⟩, ⟨578, true, (649/5000)⟩, ⟨137, false, (370457/1000000)⟩, ⟨367, true, (130307/1000000)⟩, ⟨356, true, (103949/250000)⟩, ⟨169, true, (25293/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [65, 83, 105, 46, 101, 80, 47], ⟨689, true, (360511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [63, 37, 108, 111, 33, 32], ⟨26, true, (105281/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [64, 38, 109, 112, 68, 90], ⟨356, false, (4621/8000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [65, 39, 110, 113, 64, 81], ⟨568, false, (592559/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [16, 39, 107, 111, 115, 49], ⟨36, true, (84169/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [17, 40, 108, 112, 111, 45], ⟨68, true, (159229/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [18, 41, 109, 113, 121, 105, 20], ⟨236, true, (9617/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,5, true⟩, [19, 42, 110, 114, 76, 99], ⟨256, false, (316153/1000000)⟩⟩]
def state8 : List Endpoint := [⟨256, false, (316153/1000000)⟩, ⟨236, true, (9617/62500)⟩, ⟨68, true, (159229/1000000)⟩, ⟨36, true, (84169/500000)⟩, ⟨568, false, (592559/1000000)⟩, ⟨356, false, (4621/8000)⟩, ⟨26, true, (105281/1000000)⟩, ⟨689, true, (360511/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [20, 43, 111, 115, 71, 26, 89], ⟨369, false, (428111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [70, 26, 3, 116, 52, 110], ⟨69, true, (97861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 13, 50, 36, 114, 83, 57], ⟨179, true, (24209/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [71, 94, 102, 4, 45, 29, 84], ⟨569, true, (144013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [71, 54, 103, 33, 69, 62], ⟨169, false, (9023/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 22, 33, 108, 113, 100], ⟨347, true, (104601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 22, 29, 109, 112, 100, 94], ⟨378, true, (11547/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [72, 22, 104, 106, 113, 54, 95], ⟨368, true, (144559/1000000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (144559/1000000)⟩, ⟨378, true, (11547/100000)⟩, ⟨347, true, (104601/1000000)⟩, ⟨169, false, (9023/31250)⟩, ⟨569, true, (144013/1000000)⟩, ⟨179, true, (24209/125000)⟩, ⟨69, true, (97861/1000000)⟩, ⟨369, false, (428111/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [71, 25, 60, 2, 34, 93, 89], ⟨579, true, (144831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [71, 25, 98, 3, 10, 38, 106], ⟨267, true, (35347/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 26, 99, 4, 101, 60, 25], ⟨167, true, (113857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [16, 54, 24, 103, 105, 97, 94], ⟨478, true, (61473/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [72, 3, 101, 104, 135, 51, 132], ⟨27, true, (5253/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [70, 93, 24, 95, 27, 104, 5], ⟨367, true, (150979/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [18, 23, 25, 57, 133, 17, 63], ⟨37, true, (113431/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [71, 94, 12, 95, 48, 124], ⟨78, true, (81441/500000)⟩⟩]
def state10 : List Endpoint := [⟨78, true, (81441/500000)⟩, ⟨37, true, (113431/500000)⟩, ⟨367, true, (150979/1000000)⟩, ⟨27, true, (5253/31250)⟩, ⟨478, true, (61473/500000)⟩, ⟨167, true, (113857/1000000)⟩, ⟨267, true, (35347/250000)⟩, ⟨579, true, (144831/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨78, true, (81441/500000)⟩, ⟨37, true, (113431/500000)⟩, ⟨367, true, (150979/1000000)⟩, ⟨27, true, (5253/31250)⟩, ⟨478, true, (61473/500000)⟩, ⟨167, true, (113857/1000000)⟩, ⟨267, true, (35347/250000)⟩, ⟨579, true, (144831/1000000)⟩, ⟨368, true, (144559/1000000)⟩, ⟨378, true, (11547/100000)⟩, ⟨169, false, (9023/31250)⟩, ⟨569, true, (144013/1000000)⟩, ⟨179, true, (24209/125000)⟩, ⟨69, true, (97861/1000000)⟩, ⟨369, false, (428111/1000000)⟩, ⟨256, false, (316153/1000000)⟩, ⟨236, true, (9617/62500)⟩, ⟨36, true, (84169/500000)⟩, ⟨568, false, (592559/1000000)⟩, ⟨356, false, (4621/8000)⟩, ⟨26, true, (105281/1000000)⟩, ⟨689, true, (360511/1000000)⟩, ⟨679, true, (75851/500000)⟩, ⟨678, true, (4099/40000)⟩, ⟨137, false, (370457/1000000)⟩, ⟨169, true, (25293/200000)⟩, ⟨127, false, (51789/100000)⟩, ⟨57, false, (246329/500000)⟩, ⟨358, true, (131323/1000000)⟩, ⟨28, true, (124327/1000000)⟩, ⟨123, true, (80243/250000)⟩, ⟨57, true, (357773/1000000)⟩, ⟨45, true, (21461/50000)⟩, ⟨256, true, (158243/1000000)⟩, ⟨369, true, (209811/1000000)⟩, ⟨59, true, (32377/250000)⟩, ⟨189, false, (37829305251/62500000000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨139, false, (19542957677/31250000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨135, false, (859207/1000000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨37, false, (810427088209/2000000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (622768977147/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (98605656041/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (271516512277/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (101314596441/250000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨249, true, (231515097751/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨234, true, (94615584597/500000000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (167499346397/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 31, 35, 36, 37, 40, 47, 50, 53, 61, 62, 67, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 127, 128, 129, 131, 132, 133, 134, 139] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [36, 58, 12, 59, 30, 80, 79], ⟨237, true, (32813/200000)⟩⟩, ⟨.polynomial 51, [84, 3], ⟨35, true, (750829/1000000)⟩⟩, ⟨.polynomial 52, [85, 25], ⟨58, true, (28093/40000)⟩⟩, ⟨.polynomial 53, [86, 26], ⟨89, true, (28093/40000)⟩⟩, ⟨.polynomial 54, [66, 9], ⟨124, true, (713707/1000000)⟩⟩, ⟨.polynomial 0, [8, 93, 83], ⟨24, true, (22131/62500)⟩⟩, ⟨.polynomial 55, [26, 92, 39], ⟨25, true, (89131/250000)⟩⟩, ⟨.polynomial 56, [24, 20, 41], ⟨39, true, (47601/100000)⟩⟩]
def state11 : List Endpoint := [⟨39, true, (47601/100000)⟩, ⟨25, true, (89131/250000)⟩, ⟨24, true, (22131/62500)⟩, ⟨124, true, (713707/1000000)⟩, ⟨89, true, (28093/40000)⟩, ⟨58, true, (28093/40000)⟩, ⟨35, true, (750829/1000000)⟩, ⟨237, true, (32813/200000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [96, 8, 12], ⟨48, true, (94707/250000)⟩⟩, ⟨.polynomial 58, [92, 22, 31], ⟨79, true, (342563/1000000)⟩⟩, ⟨.polynomial 2, [26, 84, 77], ⟨123, true, (10621/31250)⟩⟩, ⟨.polynomial 59, [89, 17, 73], ⟨246, true, (81847/250000)⟩⟩, ⟨.polynomial 60, [86, 84, 37], ⟨129, true, (62493/200000)⟩⟩, ⟨.polynomial 61, [81, 79, 20], ⟨359, true, (330831/1000000)⟩⟩, ⟨.polynomial 62, [23, 80, 72], ⟨389, true, (30147/100000)⟩⟩, ⟨.polynomial 63, [77, 19, 38], ⟨468, true, (318421/1000000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (318421/1000000)⟩, ⟨389, true, (30147/100000)⟩, ⟨359, true, (330831/1000000)⟩, ⟨129, true, (62493/200000)⟩, ⟨246, true, (81847/250000)⟩, ⟨123, true, (10621/31250)⟩, ⟨79, true, (342563/1000000)⟩, ⟨48, true, (94707/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [75, 28, 74], ⟨189, true, (47459/125000)⟩⟩, ⟨.polynomial 64, [11, 103, 10, 106, 66], ⟨26, true, (861/8000)⟩⟩, ⟨.polynomial 65, [16, 101, 19, 104, 45], ⟨36, true, (2307/12500)⟩⟩, ⟨.polynomial 6, [108, 16, 10, 105, 68], ⟨68, true, (163743/1000000)⟩⟩, ⟨.polynomial 66, [106, 16, 55, 0, 68], ⟨69, true, (49711/500000)⟩⟩, ⟨.polynomial 67, [103, 95, 10, 9, 67], ⟨236, true, (31319/200000)⟩⟩, ⟨.polynomial 68, [20, 86, 54, 50, 70], ⟨345, true, (9063/62500)⟩⟩, ⟨.polynomial 11, [21, 83, 110, 9, 64], ⟨59, true, (145763/1000000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (145763/1000000)⟩, ⟨345, true, (9063/62500)⟩, ⟨236, true, (31319/200000)⟩, ⟨69, true, (49711/500000)⟩, ⟨68, true, (163743/1000000)⟩, ⟨36, true, (2307/12500)⟩, ⟨26, true, (861/8000)⟩, ⟨189, true, (47459/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [105, 84, 100, 10, 65], ⟨259, true, (224191/1000000)⟩⟩, ⟨.polynomial 13, [20, 92, 99, 96, 72], ⟨146, true, (19481/100000)⟩⟩, ⟨.polynomial 70, [57, 35, 26, 94, 77], ⟨578, true, (69667/500000)⟩⟩, ⟨.polynomial 14, [58, 93, 17, 95, 78], ⟨579, true, (160733/1000000)⟩⟩, ⟨.polynomial 15, [57, 13, 24, 108, 71], ⟨38, true, (122131/1000000)⟩⟩, ⟨.polynomial 17, [109, 12, 102, 14, 72], ⟨138, true, (187103/1000000)⟩⟩, ⟨.polynomial 19, [8, 6, 102, 28, 109, 116, 86], ⟨369, true, (5741/25000)⟩⟩, ⟨.polynomial 71, [90, 29, 40, 118, 1, 62, 79], ⟨137, true, (22423/125000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (22423/125000)⟩, ⟨369, true, (5741/25000)⟩, ⟨138, true, (187103/1000000)⟩, ⟨38, true, (122131/1000000)⟩, ⟨579, true, (160733/1000000)⟩, ⟨578, true, (69667/500000)⟩, ⟨146, true, (19481/100000)⟩, ⟨259, true, (224191/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [101, 104, 92, 10, 18, 106, 47], ⟨139, true, (10457/31250)⟩⟩, ⟨.polynomial 23, [102, 105, 93, 11, 19, 107, 72], ⟨256, true, (84583/500000)⟩⟩, ⟨.polynomial 72, [66, 106, 120, 111, 123, 9, 88], ⟨456, true, (264853/1000000)⟩⟩, ⟨.polynomial 73, [118, 63, 58, 33, 15, 103, 54], ⟨78, true, (180709/1000000)⟩⟩, ⟨.polynomial 25, [122, 4, 119, 105, 67, 103, 88], ⟨567, true, (93167/500000)⟩⟩, ⟨.polynomial 27, [113, 103, 97, 36, 24, 105, 61], ⟨259, true, (240183/1000000)⟩⟩, ⟨.polynomial 74, [3, 47, 22, 106, 102, 40, 56], ⟨347, true, (125281/1000000)⟩⟩, ⟨.polynomial 28, [33, 105, 117, 31, 127, 118, 81], ⟨27, true, (17703/100000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (17703/100000)⟩, ⟨347, true, (125281/1000000)⟩, ⟨259, true, (240183/1000000)⟩, ⟨567, true, (93167/500000)⟩, ⟨78, true, (180709/1000000)⟩, ⟨456, true, (264853/1000000)⟩, ⟨256, true, (84583/500000)⟩, ⟨139, true, (10457/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨27, true, (17703/100000)⟩, ⟨347, true, (125281/1000000)⟩, ⟨259, true, (240183/1000000)⟩, ⟨567, true, (93167/500000)⟩, ⟨78, true, (180709/1000000)⟩, ⟨456, true, (264853/1000000)⟩, ⟨256, true, (84583/500000)⟩, ⟨139, true, (10457/31250)⟩, ⟨369, true, (5741/25000)⟩, ⟨38, true, (122131/1000000)⟩, ⟨579, true, (160733/1000000)⟩, ⟨578, true, (69667/500000)⟩, ⟨146, true, (19481/100000)⟩, ⟨59, true, (145763/1000000)⟩, ⟨345, true, (9063/62500)⟩, ⟨236, true, (31319/200000)⟩, ⟨69, true, (49711/500000)⟩, ⟨68, true, (163743/1000000)⟩, ⟨36, true, (2307/12500)⟩, ⟨26, true, (861/8000)⟩, ⟨189, true, (47459/125000)⟩, ⟨468, true, (318421/1000000)⟩, ⟨389, true, (30147/100000)⟩, ⟨129, true, (62493/200000)⟩, ⟨246, true, (81847/250000)⟩, ⟨48, true, (94707/250000)⟩, ⟨124, true, (713707/1000000)⟩, ⟨89, true, (28093/40000)⟩, ⟨58, true, (28093/40000)⟩, ⟨35, true, (750829/1000000)⟩, ⟨367, true, (150979/1000000)⟩, ⟨368, true, (144559/1000000)⟩, ⟨378, true, (11547/100000)⟩, ⟨169, false, (9023/31250)⟩, ⟨569, true, (144013/1000000)⟩, ⟨369, false, (428111/1000000)⟩, ⟨256, false, (316153/1000000)⟩, ⟨568, false, (592559/1000000)⟩, ⟨689, true, (360511/1000000)⟩, ⟨679, true, (75851/500000)⟩, ⟨678, true, (4099/40000)⟩, ⟨127, false, (51789/100000)⟩, ⟨57, false, (246329/500000)⟩, ⟨57, true, (357773/1000000)⟩, ⟨45, true, (21461/50000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (622768977147/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (98605656041/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨249, true, (231515097751/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (167499346397/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 35, 36, 37, 38, 42, 48, 49, 50, 51, 54, 55, 58, 61, 62, 63, 66, 67, 71, 72, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 75, [29, 40, 73, 17, 43, 31, 37], ⟨37, true, (9713/40000)⟩⟩, ⟨.polynomial 76, [45, 39, 70, 17, 26, 35, 55], ⟨469, true, (2009/8000)⟩⟩, ⟨.polynomial 31, [2, 92, 83], ⟨24, true, (36303/100000)⟩⟩, ⟨.polynomial 32, [22, 91, 9], ⟨25, true, (369791/1000000)⟩⟩, ⟨.polynomial 33, [22, 91, 76], ⟨13, true, (1158/3125)⟩⟩, ⟨.polynomial 34, [96, 93, 10], ⟨45, true, (450853/1000000)⟩⟩, ⟨.polynomial 35, [97, 93, 18], ⟨14, true, (38081/100000)⟩⟩, ⟨.polynomial 36, [98, 23, 5], ⟨49, true, (443547/1000000)⟩⟩]
def state16 : List Endpoint := [⟨49, true, (443547/1000000)⟩, ⟨14, true, (38081/100000)⟩, ⟨45, true, (450853/1000000)⟩, ⟨13, true, (1158/3125)⟩, ⟨25, true, (369791/1000000)⟩, ⟨24, true, (36303/100000)⟩, ⟨469, true, (2009/8000)⟩, ⟨37, true, (9713/40000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [96, 93, 11], ⟨57, true, (186167/500000)⟩⟩, ⟨.polynomial 39, [94, 25, 48], ⟨79, true, (86031/250000)⟩⟩, ⟨.polynomial 40, [25, 87, 82], ⟨123, true, (68519/200000)⟩⟩, ⟨.polynomial 77, [63, 35, 88], ⟨146, false, (8051/20000)⟩⟩, ⟨.polynomial 45, [85, 83, 22], ⟨359, true, (346733/1000000)⟩⟩, ⟨.polynomial 78, [85, 48, 46], ⟨139, false, (623847/1000000)⟩⟩, ⟨.polynomial 46, [17, 25, 54], ⟨568, true, (428143/1000000)⟩⟩, ⟨.polynomial 48, [5, 74], ⟨279, true, (53063/250000)⟩⟩]
def state17 : List Endpoint := [⟨279, true, (53063/250000)⟩, ⟨568, true, (428143/1000000)⟩, ⟨139, false, (623847/1000000)⟩, ⟨359, true, (346733/1000000)⟩, ⟨146, false, (8051/20000)⟩, ⟨123, true, (68519/200000)⟩, ⟨79, true, (86031/250000)⟩, ⟨57, true, (186167/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [5, 57], ⟨237, true, (169157/1000000)⟩⟩, ⟨.polynomial 50, [39, 64], ⟨358, true, (141899/1000000)⟩⟩, ⟨.polynomial 79, [32], ⟨135, false, (53437/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [81, 100, 109, 19, 11, 99], ⟨479, true, (159039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [81, 26, 108, 39, 106, 43, 85], ⟨169, true, (13107/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 97, 37, 40, 50, 105, 8], ⟨356, true, (55839/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [81, 98, 38, 41, 31, 105, 44], ⟨368, true, (157143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [81, 96, 14, 22, 81], ⟨37, false, (393873/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, false, (393873/1000000)⟩, ⟨368, true, (157143/1000000)⟩, ⟨356, true, (55839/125000)⟩, ⟨169, true, (13107/100000)⟩, ⟨479, true, (159039/1000000)⟩, ⟨135, false, (53437/62500)⟩, ⟨358, true, (141899/1000000)⟩, ⟨237, true, (169157/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [82, 97, 15, 23, 19, 5], ⟨137, false, (43979/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [83, 98, 16, 24, 38, 12], ⟨579, true, (10377/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 99, 17, 25, 112, 33, 91], ⟨179, true, (98853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 99, 114, 45, 31, 59, 91], ⟨678, true, (110291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 100, 115, 46, 18, 99, 1], ⟨679, true, (82511/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [86, 101, 116, 47, 56, 51, 49], ⟨689, true, (388737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [85, 35, 118, 121, 27, 26], ⟨26, true, (110987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [86, 36, 119, 122, 89, 45], ⟨356, false, (576987/1000000)⟩⟩]
def state19 : List Endpoint := [⟨356, false, (576987/1000000)⟩, ⟨26, true, (110987/1000000)⟩, ⟨689, true, (388737/1000000)⟩, ⟨679, true, (82511/500000)⟩, ⟨678, true, (110291/1000000)⟩, ⟨179, true, (98853/500000)⟩, ⟨579, true, (10377/62500)⟩, ⟨137, false, (43979/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [74, 35, 117, 120, 61, 31], ⟨36, true, (187573/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [75, 36, 118, 121, 61, 37], ⟨68, true, (41673/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [76, 37, 119, 122, 126, 118, 17], ⟨236, true, (158337/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [77, 38, 120, 123, 91, 22, 106], ⟨369, false, (84389/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [90, 21, 2, 124, 49, 63], ⟨69, true, (4119/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [91, 48, 41, 28, 123, 102, 57], ⟨179, true, (53913/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [91, 110, 115, 3, 40, 25, 103], ⟨569, true, (77573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [91, 51, 116, 63, 89, 85], ⟨169, false, (55827/200000)⟩⟩]
def state20 : List Endpoint := [⟨169, false, (55827/200000)⟩, ⟨569, true, (77573/500000)⟩, ⟨179, true, (53913/250000)⟩, ⟨69, true, (4119/40000)⟩, ⟨369, false, (84389/200000)⟩, ⟨236, true, (158337/1000000)⟩, ⟨68, true, (41673/250000)⟩, ⟨36, true, (187573/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨169, false, (55827/200000)⟩, ⟨569, true, (77573/500000)⟩, ⟨179, true, (53913/250000)⟩, ⟨69, true, (4119/40000)⟩, ⟨369, false, (84389/200000)⟩, ⟨236, true, (158337/1000000)⟩, ⟨36, true, (187573/1000000)⟩, ⟨356, false, (576987/1000000)⟩, ⟨26, true, (110987/1000000)⟩, ⟨689, true, (388737/1000000)⟩, ⟨679, true, (82511/500000)⟩, ⟨678, true, (110291/1000000)⟩, ⟨579, true, (10377/62500)⟩, ⟨137, false, (43979/125000)⟩, ⟨37, false, (393873/1000000)⟩, ⟨368, true, (157143/1000000)⟩, ⟨356, true, (55839/125000)⟩, ⟨169, true, (13107/100000)⟩, ⟨479, true, (159039/1000000)⟩, ⟨135, false, (53437/62500)⟩, ⟨358, true, (141899/1000000)⟩, ⟨237, true, (169157/1000000)⟩, ⟨279, true, (53063/250000)⟩, ⟨139, false, (623847/1000000)⟩, ⟨146, false, (8051/20000)⟩, ⟨123, true, (68519/200000)⟩, ⟨57, true, (186167/500000)⟩, ⟨14, true, (38081/100000)⟩, ⟨45, true, (450853/1000000)⟩, ⟨24, true, (36303/100000)⟩, ⟨347, true, (125281/1000000)⟩, ⟨259, true, (240183/1000000)⟩, ⟨567, true, (93167/500000)⟩, ⟨78, true, (180709/1000000)⟩, ⟨256, true, (84583/500000)⟩, ⟨369, true, (5741/25000)⟩, ⟨38, true, (122131/1000000)⟩, ⟨578, true, (69667/500000)⟩, ⟨146, true, (19481/100000)⟩, ⟨468, true, (318421/1000000)⟩, ⟨389, true, (30147/100000)⟩, ⟨129, true, (62493/200000)⟩, ⟨246, true, (81847/250000)⟩, ⟨124, true, (713707/1000000)⟩, ⟨35, true, (750829/1000000)⟩, ⟨367, true, (150979/1000000)⟩, ⟨256, false, (316153/1000000)⟩, ⟨568, false, (592559/1000000)⟩, ⟨127, false, (51789/100000)⟩, ⟨57, false, (246329/500000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (622768977147/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (98605656041/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (167499346397/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 33, 34, 37, 41, 42, 43, 44, 46, 48, 49, 51, 52, 61, 62, 63, 64, 66, 69, 70, 76, 77, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [56, 18, 22, 85, 87, 80, 40], ⟨378, true, (23637/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 19, 77, 31, 26, 44, 42], ⟨127, true, (381703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [55, 20, 78, 32, 7, 44, 83], ⟨267, true, (145929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 21, 79, 33, 80, 41, 20], ⟨167, true, (116411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [11, 36, 49, 82, 84, 78, 43], ⟨478, true, (129333/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 74, 42, 76, 21, 82, 20], ⟨367, true, (19941/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [53, 17, 43, 38, 50, 12, 42], ⟨37, true, (31817/125000)⟩⟩, ⟨.polynomial 51, [96, 1], ⟨35, true, (379689/500000)⟩⟩]
def state21 : List Endpoint := [⟨35, true, (379689/500000)⟩, ⟨37, true, (31817/125000)⟩, ⟨367, true, (19941/125000)⟩, ⟨478, true, (129333/1000000)⟩, ⟨167, true, (116411/1000000)⟩, ⟨267, true, (145929/1000000)⟩, ⟨127, true, (381703/1000000)⟩, ⟨378, true, (23637/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [97, 19], ⟨58, true, (710141/1000000)⟩⟩, ⟨.polynomial 53, [98, 20], ⟨89, true, (710141/1000000)⟩⟩, ⟨.polynomial 54, [82, 6], ⟨124, true, (716261/1000000)⟩⟩, ⟨.polynomial 55, [19, 103, 45], ⟨25, true, (373153/1000000)⟩⟩, ⟨.polynomial 56, [18, 15, 47], ⟨39, true, (130047/250000)⟩⟩, ⟨.polynomial 57, [107, 46, 8], ⟨48, true, (201521/500000)⟩⟩, ⟨.polynomial 58, [103, 17, 24], ⟨79, true, (360997/1000000)⟩⟩, ⟨.polynomial 2, [20, 97, 92], ⟨123, true, (344337/1000000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (344337/1000000)⟩, ⟨79, true, (360997/1000000)⟩, ⟨48, true, (201521/500000)⟩, ⟨39, true, (130047/250000)⟩, ⟨25, true, (373153/1000000)⟩, ⟨124, true, (716261/1000000)⟩, ⟨89, true, (710141/1000000)⟩, ⟨58, true, (710141/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [101, 13, 88], ⟨246, true, (331929/1000000)⟩⟩, ⟨.polynomial 80, [102, 39, 35], ⟨249, true, (464291/1000000)⟩⟩, ⟨.polynomial 60, [100, 99, 35], ⟨129, true, (31707/100000)⟩⟩, ⟨.polynomial 81, [49, 13, 91], ⟨346, true, (377809/1000000)⟩⟩, ⟨.polynomial 61, [98, 96, 32], ⟨359, true, (11001/31250)⟩⟩, ⟨.polynomial 62, [20, 97, 89], ⟨389, true, (60837/200000)⟩⟩, ⟨.polynomial 63, [94, 17, 33], ⟨468, true, (20789/62500)⟩⟩, ⟨.polynomial 3, [92, 25, 91], ⟨189, true, (100413/250000)⟩⟩]
def state23 : List Endpoint := [⟨189, true, (100413/250000)⟩, ⟨468, true, (20789/62500)⟩, ⟨389, true, (60837/200000)⟩, ⟨359, true, (11001/31250)⟩, ⟨346, true, (377809/1000000)⟩, ⟨129, true, (31707/100000)⟩, ⟨249, true, (464291/1000000)⟩, ⟨246, true, (331929/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 82, [120, 15, 12, 60, 87], ⟨28, true, (64953/500000)⟩⟩, ⟨.polynomial 64, [54, 117, 13, 120, 85], ⟨26, true, (111497/1000000)⟩⟩, ⟨.polynomial 65, [18, 115, 19, 118, 75], ⟨36, true, (95699/500000)⟩⟩, ⟨.polynomial 6, [122, 18, 13, 119, 87], ⟨68, true, (84297/500000)⟩⟩, ⟨.polynomial 10, [55, 113, 122, 17, 95], ⟨147, true, (192457/1000000)⟩⟩, ⟨.polynomial 68, [21, 103, 57, 49, 88], ⟨345, true, (77333/500000)⟩⟩, ⟨.polynomial 11, [22, 100, 123, 9, 49], ⟨59, true, (30313/200000)⟩⟩, ⟨.polynomial 83, [20, 27, 113, 2, 79], ⟨146, true, (195561/1000000)⟩⟩]
def state24 : List Endpoint := [⟨146, true, (195561/1000000)⟩, ⟨59, true, (30313/200000)⟩, ⟨345, true, (77333/500000)⟩, ⟨147, true, (192457/1000000)⟩, ⟨68, true, (84297/500000)⟩, ⟨36, true, (95699/500000)⟩, ⟨26, true, (111497/1000000)⟩, ⟨28, true, (64953/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 84, [124, 41, 4, 33, 79], ⟨69, true, (1643/15625)⟩⟩, ⟨.polynomial 85, [16, 110, 115, 13, 57], ⟨236, true, (2562/15625)⟩⟩, ⟨.polynomial 70, [60, 33, 67, 112, 48], ⟨578, true, (15439/100000)⟩⟩, ⟨.polynomial 14, [61, 111, 20, 113, 49], ⟨579, true, (173151/1000000)⟩⟩, ⟨.polynomial 15, [11, 14, 26, 123, 90], ⟨38, true, (31353/250000)⟩⟩, ⟨.polynomial 19, [3, 6, 118, 29, 123, 129, 103], ⟨369, true, (234903/1000000)⟩⟩, ⟨.polynomial 23, [117, 119, 108, 4, 17, 120, 84], ⟨139, true, (343029/1000000)⟩⟩, ⟨.polynomial 23, [118, 120, 109, 5, 18, 121, 62], ⟨256, true, (2173/12500)⟩⟩]
def state25 : List Endpoint := [⟨256, true, (2173/12500)⟩, ⟨139, true, (343029/1000000)⟩, ⟨369, true, (234903/1000000)⟩, ⟨38, true, (31353/250000)⟩, ⟨579, true, (173151/1000000)⟩, ⟨578, true, (15439/100000)⟩, ⟨236, true, (2562/15625)⟩, ⟨69, true, (1643/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨256, true, (2173/12500)⟩, ⟨139, true, (343029/1000000)⟩, ⟨369, true, (234903/1000000)⟩, ⟨38, true, (31353/250000)⟩, ⟨579, true, (173151/1000000)⟩, ⟨578, true, (15439/100000)⟩, ⟨236, true, (2562/15625)⟩, ⟨69, true, (1643/15625)⟩, ⟨146, true, (195561/1000000)⟩, ⟨59, true, (30313/200000)⟩, ⟨345, true, (77333/500000)⟩, ⟨68, true, (84297/500000)⟩, ⟨36, true, (95699/500000)⟩, ⟨26, true, (111497/1000000)⟩, ⟨189, true, (100413/250000)⟩, ⟨468, true, (20789/62500)⟩, ⟨389, true, (60837/200000)⟩, ⟨359, true, (11001/31250)⟩, ⟨129, true, (31707/100000)⟩, ⟨249, true, (464291/1000000)⟩, ⟨246, true, (331929/1000000)⟩, ⟨123, true, (344337/1000000)⟩, ⟨79, true, (360997/1000000)⟩, ⟨48, true, (201521/500000)⟩, ⟨39, true, (130047/250000)⟩, ⟨124, true, (716261/1000000)⟩, ⟨89, true, (710141/1000000)⟩, ⟨35, true, (379689/500000)⟩, ⟨367, true, (19941/125000)⟩, ⟨167, true, (116411/1000000)⟩, ⟨267, true, (145929/1000000)⟩, ⟨127, true, (381703/1000000)⟩, ⟨378, true, (23637/200000)⟩, ⟨169, false, (55827/200000)⟩, ⟨569, true, (77573/500000)⟩, ⟨179, true, (53913/250000)⟩, ⟨369, false, (84389/200000)⟩, ⟨356, false, (576987/1000000)⟩, ⟨689, true, (388737/1000000)⟩, ⟨679, true, (82511/500000)⟩, ⟨678, true, (110291/1000000)⟩, ⟨137, false, (43979/125000)⟩, ⟨368, true, (157143/1000000)⟩, ⟨356, true, (55839/125000)⟩, ⟨135, false, (53437/62500)⟩, ⟨358, true, (141899/1000000)⟩, ⟨237, true, (169157/1000000)⟩, ⟨57, true, (186167/500000)⟩, ⟨45, true, (450853/1000000)⟩, ⟨24, true, (36303/100000)⟩, ⟨259, true, (240183/1000000)⟩, ⟨256, false, (316153/1000000)⟩, ⟨568, false, (592559/1000000)⟩, ⟨127, false, (51789/100000)⟩, ⟨57, false, (246329/500000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (622768977147/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (98605656041/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 34, 36, 37, 38, 39, 40, 41, 42, 44, 47, 49, 50, 51, 53, 55, 56, 59, 60, 61, 66, 68, 69, 71, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 86, [75, 46, 1, 88, 17, 31, 44], ⟨279, true, (212873/1000000)⟩⟩, ⟨.polynomial 72, [49, 87, 98, 20, 100, 51, 70], ⟨456, true, (137039/500000)⟩⟩, ⟨.polynomial 87, [99, 1, 96, 52, 49, 88, 71], ⟨567, true, (195807/1000000)⟩⟩, ⟨.polynomial 73, [97, 48, 43, 30, 14, 86, 40], ⟨78, true, (122/625)⟩⟩, ⟨.polynomial 88, [79, 16, 99, 47, 13, 86, 40], ⟨15, true, (3481/20000)⟩⟩, ⟨.polynomial 27, [94, 86, 80, 51, 23, 88, 46], ⟨259, true, (255461/1000000)⟩⟩, ⟨.polynomial 74, [4, 38, 21, 89, 85, 34, 58], ⟨347, true, (26381/200000)⟩⟩, ⟨.polynomial 28, [56, 88, 97, 31, 105, 98, 65], ⟨27, true, (2893/15625)⟩⟩]
def state26 : List Endpoint := [⟨27, true, (2893/15625)⟩, ⟨347, true, (26381/200000)⟩, ⟨259, true, (255461/1000000)⟩, ⟨15, true, (3481/20000)⟩, ⟨78, true, (122/625)⟩, ⟨567, true, (195807/1000000)⟩, ⟨456, true, (137039/500000)⟩, ⟨279, true, (212873/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [35, 48, 91, 19, 55, 50, 60], ⟨37, true, (266541/1000000)⟩⟩, ⟨.polynomial 89, [109, 47, 101, 16, 12, 95, 45], ⟨28, true, (68249/500000)⟩⟩, ⟨.polynomial 76, [58, 48, 89, 17, 33, 44, 74], ⟨469, true, (56897/200000)⟩⟩, ⟨.polynomial 90, [59, 84, 90, 33, 34, 15, 75], ⟨479, true, (166951/1000000)⟩⟩, ⟨.polynomial 91, [105, 47, 101, 93, 33, 16, 56], ⟨279, true, (213517/1000000)⟩⟩, ⟨.polynomial 31, [5, 111, 103], ⟨24, true, (23197/62500)⟩⟩, ⟨.polynomial 32, [27, 111, 14], ⟨25, true, (378337/1000000)⟩⟩, ⟨.polynomial 33, [27, 111, 97], ⟨13, true, (188699/500000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (188699/500000)⟩, ⟨25, true, (378337/1000000)⟩, ⟨24, true, (23197/62500)⟩, ⟨279, true, (213517/1000000)⟩, ⟨479, true, (166951/1000000)⟩, ⟨469, true, (56897/200000)⟩, ⟨28, true, (68249/500000)⟩, ⟨37, true, (266541/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [115, 113, 14], ⟨45, true, (230039/500000)⟩⟩, ⟨.polynomial 35, [116, 113, 25], ⟨14, true, (381561/1000000)⟩⟩, ⟨.polynomial 36, [117, 25, 7], ⟨49, true, (482637/1000000)⟩⟩, ⟨.polynomial 37, [116, 113, 16], ⟨57, true, (381807/1000000)⟩⟩, ⟨.polynomial 92, [0, 16, 25], ⟨58, true, (731397/1000000)⟩⟩, ⟨.polynomial 39, [115, 28, 60], ⟨79, true, (181587/500000)⟩⟩, ⟨.polynomial 40, [28, 109, 104], ⟨123, true, (21873/62500)⟩⟩, ⟨.polynomial 77, [85, 43, 110], ⟨146, false, (398009/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, false, (398009/1000000)⟩, ⟨123, true, (21873/62500)⟩, ⟨79, true, (181587/500000)⟩, ⟨58, true, (731397/1000000)⟩, ⟨57, true, (381807/1000000)⟩, ⟨49, true, (482637/1000000)⟩, ⟨14, true, (381561/1000000)⟩, ⟨45, true, (230039/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 93, [114, 11, 12], ⟨249, true, (118367/250000)⟩⟩, ⟨.polynomial 45, [108, 106, 29], ⟨359, true, (359151/1000000)⟩⟩, ⟨.polynomial 78, [108, 62, 59], ⟨139, false, (7601/12500)⟩⟩, ⟨.polynomial 46, [24, 32, 67], ⟨568, true, (57561/125000)⟩⟩, ⟨.polynomial 48, [6, 97], ⟨279, true, (224001/1000000)⟩⟩, ⟨.polynomial 50, [45, 86], ⟨358, true, (143177/1000000)⟩⟩, ⟨.polynomial 79, [40], ⟨135, false, (422667/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [103, 121, 129, 23, 13, 56], ⟨147, true, (48147/250000)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (48147/250000)⟩, ⟨135, false, (422667/500000)⟩, ⟨358, true, (143177/1000000)⟩, ⟨279, true, (224001/1000000)⟩, ⟨568, true, (57561/125000)⟩, ⟨139, false, (7601/12500)⟩, ⟨359, true, (359151/1000000)⟩, ⟨249, true, (118367/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨147, true, (48147/250000)⟩, ⟨135, false, (422667/500000)⟩, ⟨358, true, (143177/1000000)⟩, ⟨279, true, (224001/1000000)⟩, ⟨568, true, (57561/125000)⟩, ⟨139, false, (7601/12500)⟩, ⟨359, true, (359151/1000000)⟩, ⟨249, true, (118367/250000)⟩, ⟨146, false, (398009/1000000)⟩, ⟨123, true, (21873/62500)⟩, ⟨79, true, (181587/500000)⟩, ⟨58, true, (731397/1000000)⟩, ⟨57, true, (381807/1000000)⟩, ⟨49, true, (482637/1000000)⟩, ⟨45, true, (230039/500000)⟩, ⟨13, true, (188699/500000)⟩, ⟨25, true, (378337/1000000)⟩, ⟨24, true, (23197/62500)⟩, ⟨28, true, (68249/500000)⟩, ⟨37, true, (266541/1000000)⟩, ⟨27, true, (2893/15625)⟩, ⟨347, true, (26381/200000)⟩, ⟨259, true, (255461/1000000)⟩, ⟨15, true, (3481/20000)⟩, ⟨78, true, (122/625)⟩, ⟨567, true, (195807/1000000)⟩, ⟨456, true, (137039/500000)⟩, ⟨256, true, (2173/12500)⟩, ⟨369, true, (234903/1000000)⟩, ⟨38, true, (31353/250000)⟩, ⟨578, true, (15439/100000)⟩, ⟨236, true, (2562/15625)⟩, ⟨69, true, (1643/15625)⟩, ⟨146, true, (195561/1000000)⟩, ⟨59, true, (30313/200000)⟩, ⟨36, true, (95699/500000)⟩, ⟨26, true, (111497/1000000)⟩, ⟨189, true, (100413/250000)⟩, ⟨468, true, (20789/62500)⟩, ⟨389, true, (60837/200000)⟩, ⟨129, true, (31707/100000)⟩, ⟨246, true, (331929/1000000)⟩, ⟨124, true, (716261/1000000)⟩, ⟨89, true, (710141/1000000)⟩, ⟨35, true, (379689/500000)⟩, ⟨367, true, (19941/125000)⟩, ⟨167, true, (116411/1000000)⟩, ⟨267, true, (145929/1000000)⟩, ⟨378, true, (23637/200000)⟩, ⟨179, true, (53913/250000)⟩, ⟨256, false, (316153/1000000)⟩, ⟨568, false, (592559/1000000)⟩, ⟨127, false, (51789/100000)⟩, ⟨57, false, (246329/500000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (622768977147/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (98605656041/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 50, 52, 57, 58, 59, 60, 61, 62, 64, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [71, 89, 97, 20, 13, 7], ⟨479, true, (167727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [71, 28, 97, 37, 95, 41, 75], ⟨169, true, (131869/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 87, 34, 38, 46, 94, 8], ⟨356, true, (227559/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [71, 88, 35, 39, 32, 94, 42], ⟨368, true, (10047/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [71, 86, 16, 23, 71], ⟨37, false, (961/2500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [72, 87, 17, 24, 72], ⟨357, false, (210859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [73, 88, 18, 25, 21, 7], ⟨137, false, (67469/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [74, 89, 19, 26, 41, 13], ⟨579, true, (176001/1000000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (176001/1000000)⟩, ⟨137, false, (67469/200000)⟩, ⟨357, false, (210859/1000000)⟩, ⟨37, false, (961/2500)⟩, ⟨368, true, (10047/62500)⟩, ⟨356, true, (227559/500000)⟩, ⟨169, true, (131869/1000000)⟩, ⟨479, true, (167727/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 89, 103, 43, 32, 56, 81], ⟨678, true, (3531/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [75, 90, 104, 44, 19, 89, 58], ⟨679, true, (175017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [76, 91, 105, 45, 53, 49, 47], ⟨689, true, (399377/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [75, 37, 107, 109, 28, 27], ⟨26, true, (14189/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [65, 37, 105, 108, 56, 31], ⟨36, true, (3026/15625)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [66, 38, 106, 109, 24, 37], ⟨68, true, (34983/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [67, 39, 107, 110, 81, 8], ⟨356, false, (574623/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [68, 40, 108, 111, 80, 21, 95], ⟨369, false, (1049/2500)⟩⟩]
def state31 : List Endpoint := [⟨369, false, (1049/2500)⟩, ⟨356, false, (574623/1000000)⟩, ⟨68, true, (34983/200000)⟩, ⟨36, true, (3026/15625)⟩, ⟨26, true, (14189/125000)⟩, ⟨689, true, (399377/1000000)⟩, ⟨679, true, (175017/1000000)⟩, ⟨678, true, (3531/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [79, 20, 2, 112, 50, 59], ⟨69, true, (106353/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 47, 41, 29, 111, 91, 54], ⟨179, true, (3569/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [80, 99, 104, 49, 40, 24, 92], ⟨569, true, (1993/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [80, 52, 105, 60, 78, 74], ⟨169, false, (276501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [80, 19, 23, 109, 111, 104, 59], ⟨378, true, (118513/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [73, 67, 68, 107, 63, 21], ⟨146, true, (3056/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [79, 21, 102, 43, 31, 64, 62], ⟨127, true, (96797/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [80, 22, 103, 44, 54, 64, 108], ⟨267, true, (14911/100000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (14911/100000)⟩, ⟨127, true, (96797/250000)⟩, ⟨146, true, (3056/15625)⟩, ⟨378, true, (118513/1000000)⟩, ⟨169, false, (276501/1000000)⟩, ⟨569, true, (1993/12500)⟩, ⟨179, true, (3569/15625)⟩, ⟨69, true, (106353/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [81, 23, 104, 45, 105, 2, 22], ⟨167, true, (117117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [10, 50, 70, 107, 109, 103, 63], ⟨478, true, (65891/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [80, 99, 56, 101, 118, 35, 117], ⟨237, true, (174517/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [81, 100, 57, 102, 24, 108, 23], ⟨367, true, (80963/500000)⟩⟩, ⟨.polynomial 51, [121, 0], ⟨35, true, (47611/62500)⟩⟩, ⟨.polynomial 53, [122, 20], ⟨89, true, (356421/500000)⟩⟩, ⟨.polynomial 54, [106, 5], ⟨124, true, (716967/1000000)⟩⟩, ⟨.polynomial 55, [19, 127, 58], ⟨25, true, (5943/15625)⟩⟩]
def state33 : List Endpoint := [⟨25, true, (5943/15625)⟩, ⟨124, true, (716967/1000000)⟩, ⟨89, true, (356421/500000)⟩, ⟨35, true, (47611/62500)⟩, ⟨367, true, (80963/500000)⟩, ⟨237, true, (174517/1000000)⟩, ⟨478, true, (65891/500000)⟩, ⟨167, true, (117117/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨25, true, (5943/15625)⟩, ⟨124, true, (716967/1000000)⟩, ⟨89, true, (356421/500000)⟩, ⟨35, true, (47611/62500)⟩, ⟨367, true, (80963/500000)⟩, ⟨237, true, (174517/1000000)⟩, ⟨478, true, (65891/500000)⟩, ⟨167, true, (117117/1000000)⟩, ⟨267, true, (14911/100000)⟩, ⟨127, true, (96797/250000)⟩, ⟨146, true, (3056/15625)⟩, ⟨378, true, (118513/1000000)⟩, ⟨169, false, (276501/1000000)⟩, ⟨569, true, (1993/12500)⟩, ⟨179, true, (3569/15625)⟩, ⟨69, true, (106353/1000000)⟩, ⟨369, false, (1049/2500)⟩, ⟨68, true, (34983/200000)⟩, ⟨36, true, (3026/15625)⟩, ⟨689, true, (399377/1000000)⟩, ⟨679, true, (175017/1000000)⟩, ⟨678, true, (3531/31250)⟩, ⟨579, true, (176001/1000000)⟩, ⟨137, false, (67469/200000)⟩, ⟨37, false, (961/2500)⟩, ⟨368, true, (10047/62500)⟩, ⟨356, true, (227559/500000)⟩, ⟨169, true, (131869/1000000)⟩, ⟨479, true, (167727/1000000)⟩, ⟨135, false, (422667/500000)⟩, ⟨358, true, (143177/1000000)⟩, ⟨279, true, (224001/1000000)⟩, ⟨139, false, (7601/12500)⟩, ⟨146, false, (398009/1000000)⟩, ⟨57, true, (381807/1000000)⟩, ⟨45, true, (230039/500000)⟩, ⟨24, true, (23197/62500)⟩, ⟨28, true, (68249/500000)⟩, ⟨37, true, (266541/1000000)⟩, ⟨347, true, (26381/200000)⟩, ⟨259, true, (255461/1000000)⟩, ⟨15, true, (3481/20000)⟩, ⟨78, true, (122/625)⟩, ⟨369, true, (234903/1000000)⟩, ⟨256, false, (316153/1000000)⟩, ⟨568, false, (592559/1000000)⟩, ⟨127, false, (51789/100000)⟩, ⟨57, false, (246329/500000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (98605656041/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 37, 40, 44, 46, 49, 50, 51, 53, 54, 55, 56, 60, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 94, [61, 18, 89], ⟨356, false, (572543/1000000)⟩⟩, ⟨.polynomial 56, [19, 16, 44], ⟨39, true, (13373/25000)⟩⟩, ⟨.polynomial 95, [93, 90, 12], ⟨14, true, (23849/62500)⟩⟩, ⟨.polynomial 57, [93, 45, 9], ⟨48, true, (209991/500000)⟩⟩, ⟨.polynomial 58, [90, 19, 24], ⟨79, true, (37437/100000)⟩⟩, ⟨.polynomial 59, [87, 13, 74], ⟨246, true, (33511/100000)⟩⟩, ⟨.polynomial 80, [88, 37, 34], ⟨249, true, (60591/125000)⟩⟩, ⟨.polynomial 60, [86, 85, 34], ⟨129, true, (317869/1000000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (317869/1000000)⟩, ⟨249, true, (60591/125000)⟩, ⟨246, true, (33511/100000)⟩, ⟨79, true, (37437/100000)⟩, ⟨48, true, (209991/500000)⟩, ⟨14, true, (23849/62500)⟩, ⟨39, true, (13373/25000)⟩, ⟨356, false, (572543/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 81, [47, 12, 77], ⟨346, true, (386831/1000000)⟩⟩, ⟨.polynomial 61, [84, 82, 31], ⟨359, true, (362001/1000000)⟩⟩, ⟨.polynomial 62, [21, 83, 76], ⟨389, true, (304513/1000000)⟩⟩, ⟨.polynomial 63, [80, 17, 32], ⟨468, true, (168887/500000)⟩⟩, ⟨.polynomial 3, [79, 26, 78], ⟨189, true, (25901/62500)⟩⟩, ⟨.polynomial 64, [49, 102, 13, 104, 71], ⟨26, true, (113817/1000000)⟩⟩, ⟨.polynomial 65, [17, 100, 52, 103, 61], ⟨36, true, (194117/1000000)⟩⟩, ⟨.polynomial 10, [12, 97, 105, 16, 80], ⟨147, true, (48179/250000)⟩⟩]
def state35 : List Endpoint := [⟨147, true, (48179/250000)⟩, ⟨36, true, (194117/1000000)⟩, ⟨26, true, (113817/1000000)⟩, ⟨189, true, (25901/62500)⟩, ⟨468, true, (168887/500000)⟩, ⟨389, true, (304513/1000000)⟩, ⟨359, true, (362001/1000000)⟩, ⟨346, true, (386831/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 68, [19, 87, 51, 46, 73], ⟨345, true, (78551/500000)⟩⟩, ⟨.polynomial 11, [20, 85, 58, 7, 46], ⟨59, true, (158341/1000000)⟩⟩, ⟨.polynomial 83, [19, 25, 97, 2, 64], ⟨146, true, (196743/1000000)⟩⟩, ⟨.polynomial 84, [108, 38, 36, 32, 64], ⟨69, true, (21949/200000)⟩⟩, ⟨.polynomial 85, [14, 94, 99, 11, 53], ⟨236, true, (16869/100000)⟩⟩, ⟨.polynomial 70, [55, 32, 63, 96, 45], ⟨578, true, (164939/1000000)⟩⟩, ⟨.polynomial 14, [56, 95, 17, 97, 46], ⟨579, true, (91473/500000)⟩⟩, ⟨.polynomial 96, [28, 37, 32, 96, 46], ⟨279, true, (112453/500000)⟩⟩]
def state36 : List Endpoint := [⟨279, true, (112453/500000)⟩, ⟨579, true, (91473/500000)⟩, ⟨578, true, (164939/1000000)⟩, ⟨236, true, (16869/100000)⟩, ⟨69, true, (21949/200000)⟩, ⟨146, true, (196743/1000000)⟩, ⟨59, true, (158341/1000000)⟩, ⟨345, true, (78551/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 15, [61, 13, 26, 108, 76], ⟨38, true, (64073/500000)⟩⟩, ⟨.polynomial 23, [101, 103, 93, 4, 15, 104, 57], ⟨256, true, (90297/500000)⟩⟩, ⟨.polynomial 97, [98, 104, 94, 20, 96, 105, 70], ⟨149, true, (36789/200000)⟩⟩, ⟨.polynomial 72, [62, 105, 116, 20, 118, 67, 89], ⟨456, true, (284739/1000000)⟩⟩, ⟨.polynomial 87, [117, 4, 114, 68, 62, 106, 90], ⟨567, true, (204533/1000000)⟩⟩, ⟨.polynomial 73, [115, 59, 50, 32, 46, 104, 28], ⟨78, true, (101003/500000)⟩⟩, ⟨.polynomial 88, [98, 15, 117, 56, 12, 104, 46], ⟨15, true, (17899/100000)⟩⟩, ⟨.polynomial 98, [4, 10, 23, 22, 24, 105, 86], ⟨369, true, (120951/500000)⟩⟩]
def state37 : List Endpoint := [⟨369, true, (120951/500000)⟩, ⟨15, true, (17899/100000)⟩, ⟨78, true, (101003/500000)⟩, ⟨567, true, (204533/1000000)⟩, ⟨456, true, (284739/1000000)⟩, ⟨149, true, (36789/200000)⟩, ⟨256, true, (90297/500000)⟩, ⟨38, true, (64073/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨369, true, (120951/500000)⟩, ⟨15, true, (17899/100000)⟩, ⟨78, true, (101003/500000)⟩, ⟨567, true, (204533/1000000)⟩, ⟨456, true, (284739/1000000)⟩, ⟨256, true, (90297/500000)⟩, ⟨38, true, (64073/500000)⟩, ⟨579, true, (91473/500000)⟩, ⟨578, true, (164939/1000000)⟩, ⟨236, true, (16869/100000)⟩, ⟨69, true, (21949/200000)⟩, ⟨146, true, (196743/1000000)⟩, ⟨59, true, (158341/1000000)⟩, ⟨345, true, (78551/500000)⟩, ⟨36, true, (194117/1000000)⟩, ⟨26, true, (113817/1000000)⟩, ⟨189, true, (25901/62500)⟩, ⟨468, true, (168887/500000)⟩, ⟨389, true, (304513/1000000)⟩, ⟨129, true, (317869/1000000)⟩, ⟨246, true, (33511/100000)⟩, ⟨79, true, (37437/100000)⟩, ⟨48, true, (209991/500000)⟩, ⟨39, true, (13373/25000)⟩, ⟨124, true, (716967/1000000)⟩, ⟨89, true, (356421/500000)⟩, ⟨35, true, (47611/62500)⟩, ⟨367, true, (80963/500000)⟩, ⟨237, true, (174517/1000000)⟩, ⟨167, true, (117117/1000000)⟩, ⟨267, true, (14911/100000)⟩, ⟨378, true, (118513/1000000)⟩, ⟨169, false, (276501/1000000)⟩, ⟨179, true, (3569/15625)⟩, ⟨369, false, (1049/2500)⟩, ⟨68, true, (34983/200000)⟩, ⟨689, true, (399377/1000000)⟩, ⟨679, true, (175017/1000000)⟩, ⟨678, true, (3531/31250)⟩, ⟨137, false, (67469/200000)⟩, ⟨368, true, (10047/62500)⟩, ⟨57, true, (381807/1000000)⟩, ⟨45, true, (230039/500000)⟩, ⟨24, true, (23197/62500)⟩, ⟨37, true, (266541/1000000)⟩, ⟨568, false, (592559/1000000)⟩, ⟨127, false, (51789/100000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 26, 27, 28, 30, 33, 34, 35, 36, 37, 39, 40, 43, 44, 46, 48, 49, 51, 52, 53, 55, 57, 66, 67, 68, 70, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 99, [42, 31, 69, 44, 22, 72, 56], ⟨347, true, (6801/50000)⟩⟩, ⟨.polynomial 27, [79, 71, 68, 29, 20, 73, 40], ⟨259, true, (268129/1000000)⟩⟩, ⟨.polynomial 28, [45, 72, 81, 25, 89, 82, 52], ⟨27, true, (188647/1000000)⟩⟩, ⟨.polynomial 75, [29, 41, 75, 38, 44, 43, 48], ⟨37, true, (276289/1000000)⟩⟩, ⟨.polynomial 89, [93, 40, 85, 14, 10, 79, 38], ⟨28, true, (141243/1000000)⟩⟩, ⟨.polynomial 90, [47, 70, 74, 26, 27, 12, 61], ⟨479, true, (22183/125000)⟩⟩, ⟨.polynomial 100, [49, 68, 60], ⟨14, false, (165677/250000)⟩⟩, ⟨.polynomial 31, [4, 94, 86], ⟨24, true, (374647/1000000)⟩⟩]
def state38 : List Endpoint := [⟨24, true, (374647/1000000)⟩, ⟨14, false, (165677/250000)⟩, ⟨479, true, (22183/125000)⟩, ⟨28, true, (141243/1000000)⟩, ⟨37, true, (276289/1000000)⟩, ⟨27, true, (188647/1000000)⟩, ⟨259, true, (268129/1000000)⟩, ⟨347, true, (6801/50000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 32, [23, 94, 13], ⟨25, true, (387411/1000000)⟩⟩, ⟨.polynomial 101, [24, 19, 84], ⟨29, true, (158281/500000)⟩⟩, ⟨.polynomial 102, [6, 97, 9], ⟨34, true, (505309/1000000)⟩⟩, ⟨.polynomial 103, [71, 7, 83], ⟨57, false, (244959/500000)⟩⟩, ⟨.polynomial 33, [26, 97, 83], ⟨13, true, (380117/1000000)⟩⟩, ⟨.polynomial 34, [101, 99, 17], ⟨45, true, (470739/1000000)⟩⟩, ⟨.polynomial 35, [102, 99, 25], ⟨14, true, (382743/1000000)⟩⟩, ⟨.polynomial 37, [101, 98, 18], ⟨57, true, (390533/1000000)⟩⟩]
def state39 : List Endpoint := [⟨57, true, (390533/1000000)⟩, ⟨14, true, (382743/1000000)⟩, ⟨45, true, (470739/1000000)⟩, ⟨13, true, (380117/1000000)⟩, ⟨57, false, (244959/500000)⟩, ⟨34, true, (505309/1000000)⟩, ⟨29, true, (158281/500000)⟩, ⟨25, true, (387411/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [102, 4, 99], ⟨567, false, (151959/500000)⟩⟩, ⟨.polynomial 39, [100, 27, 54], ⟨79, true, (188881/500000)⟩⟩, ⟨.polynomial 40, [27, 94, 89], ⟨123, true, (35469/100000)⟩⟩, ⟨.polynomial 104, [91, 46, 22], ⟨356, true, (459459/1000000)⟩⟩, ⟨.polynomial 45, [92, 90, 27], ⟨359, true, (184473/500000)⟩⟩, ⟨.polynomial 78, [92, 55, 53], ⟨139, false, (603101/1000000)⟩⟩, ⟨.polynomial 46, [25, 67, 60], ⟨578, false, (137517/500000)⟩⟩, ⟨.polynomial 48, [5, 84], ⟨279, true, (232999/1000000)⟩⟩]
def state40 : List Endpoint := [⟨279, true, (232999/1000000)⟩, ⟨578, false, (137517/500000)⟩, ⟨139, false, (603101/1000000)⟩, ⟨359, true, (184473/500000)⟩, ⟨356, true, (459459/1000000)⟩, ⟨123, true, (35469/100000)⟩, ⟨79, true, (188881/500000)⟩, ⟨567, false, (151959/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 50, [42, 73], ⟨358, true, (143331/1000000)⟩⟩, ⟨.polynomial 79, [38], ⟨135, false, (421449/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [90, 105, 113, 23, 16, 79], ⟨279, false, (55523/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [91, 106, 114, 24, 12, 51], ⟨147, true, (4823/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [91, 33, 114, 43, 112, 47, 95], ⟨169, true, (16501/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [90, 104, 39, 44, 35, 110, 47], ⟨368, true, (81373/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [90, 102, 14, 26, 90], ⟨37, false, (187837/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [91, 103, 15, 27, 91], ⟨357, false, (38477/200000)⟩⟩]
def state41 : List Endpoint := [⟨357, false, (38477/200000)⟩, ⟨37, false, (187837/500000)⟩, ⟨368, true, (81373/500000)⟩, ⟨169, true, (16501/125000)⟩, ⟨147, true, (4823/25000)⟩, ⟨279, false, (55523/125000)⟩, ⟨135, false, (421449/500000)⟩, ⟨358, true, (143331/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [92, 104, 16, 28, 19, 6], ⟨137, false, (1637/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [93, 105, 17, 29, 34, 106], ⟨157, true, (157437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [94, 106, 18, 30, 46, 13], ⟨579, true, (92417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 106, 120, 49, 37, 66, 101], ⟨678, true, (114111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [95, 107, 121, 50, 18, 106, 69], ⟨679, true, (3641/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [96, 108, 122, 51, 62, 55, 53], ⟨689, true, (202299/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [95, 42, 124, 126, 30, 29], ⟨26, true, (23083/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [27, 42, 122, 125, 65, 35], ⟨36, true, (197053/1000000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (197053/1000000)⟩, ⟨26, true, (23083/200000)⟩, ⟨689, true, (202299/500000)⟩, ⟨679, true, (3641/20000)⟩, ⟨678, true, (114111/1000000)⟩, ⟨579, true, (92417/500000)⟩, ⟨157, true, (157437/500000)⟩, ⟨137, false, (1637/5000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨36, true, (197053/1000000)⟩, ⟨26, true, (23083/200000)⟩, ⟨689, true, (202299/500000)⟩, ⟨679, true, (3641/20000)⟩, ⟨678, true, (114111/1000000)⟩, ⟨579, true, (92417/500000)⟩, ⟨157, true, (157437/500000)⟩, ⟨137, false, (1637/5000)⟩, ⟨357, false, (38477/200000)⟩, ⟨37, false, (187837/500000)⟩, ⟨368, true, (81373/500000)⟩, ⟨169, true, (16501/125000)⟩, ⟨147, true, (4823/25000)⟩, ⟨279, false, (55523/125000)⟩, ⟨135, false, (421449/500000)⟩, ⟨358, true, (143331/1000000)⟩, ⟨279, true, (232999/1000000)⟩, ⟨578, false, (137517/500000)⟩, ⟨139, false, (603101/1000000)⟩, ⟨359, true, (184473/500000)⟩, ⟨356, true, (459459/1000000)⟩, ⟨123, true, (35469/100000)⟩, ⟨567, false, (151959/500000)⟩, ⟨57, true, (390533/1000000)⟩, ⟨45, true, (470739/1000000)⟩, ⟨57, false, (244959/500000)⟩, ⟨34, true, (505309/1000000)⟩, ⟨24, true, (374647/1000000)⟩, ⟨14, false, (165677/250000)⟩, ⟨479, true, (22183/125000)⟩, ⟨28, true, (141243/1000000)⟩, ⟨37, true, (276289/1000000)⟩, ⟨259, true, (268129/1000000)⟩, ⟨347, true, (6801/50000)⟩, ⟨369, true, (120951/500000)⟩, ⟨15, true, (17899/100000)⟩, ⟨78, true, (101003/500000)⟩, ⟨567, true, (204533/1000000)⟩, ⟨256, true, (90297/500000)⟩, ⟨578, true, (164939/1000000)⟩, ⟨236, true, (16869/100000)⟩, ⟨69, true, (21949/200000)⟩, ⟨146, true, (196743/1000000)⟩, ⟨189, true, (25901/62500)⟩, ⟨468, true, (168887/500000)⟩, ⟨389, true, (304513/1000000)⟩, ⟨129, true, (317869/1000000)⟩, ⟨246, true, (33511/100000)⟩, ⟨124, true, (716967/1000000)⟩, ⟨367, true, (80963/500000)⟩, ⟨167, true, (117117/1000000)⟩, ⟨267, true, (14911/100000)⟩, ⟨127, false, (51789/100000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨149, false, (201826200451/500000000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨129, false, (1909535629/4000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨123, false, (1199905653/2000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (362961/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 48, 49, 50, 51, 56, 57, 58, 59, 60, 64, 67, 69, 70, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [25, 37, 89, 92, 66, 8], ⟨356, false, (22781/40000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [26, 38, 90, 93, 65, 20, 77], ⟨369, false, (415551/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [27, 39, 91, 94, 64, 19], ⟨568, false, (592063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 42, 39, 26, 93, 76, 46], ⟨179, true, (118619/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [65, 81, 86, 44, 36, 23, 77], ⟨569, true, (81461/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 47, 87, 52, 63, 59], ⟨169, false, (8583/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 35, 22, 91, 93, 86, 51], ⟨378, true, (14819/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [59, 57, 58, 89, 55, 19], ⟨146, true, (9839/50000)⟩⟩]
def state43 : List Endpoint := [⟨146, true, (9839/50000)⟩, ⟨378, true, (14819/125000)⟩, ⟨169, false, (8583/31250)⟩, ⟨569, true, (81461/500000)⟩, ⟨179, true, (118619/500000)⟩, ⟨568, false, (592063/1000000)⟩, ⟨369, false, (415551/1000000)⟩, ⟨356, false, (22781/40000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 37, 84, 41, 29, 56, 54], ⟨127, true, (77929/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [65, 38, 85, 42, 49, 56, 90], ⟨267, true, (152111/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 39, 86, 43, 87, 2, 21], ⟨167, true, (58797/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [10, 48, 60, 89, 91, 86, 55], ⟨478, true, (13297/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [65, 84, 51, 18, 100, 33, 99], ⟨237, true, (44727/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 85, 52, 19, 33, 90, 23], ⟨367, true, (163521/1000000)⟩⟩, ⟨.polynomial 51, [103, 0], ⟨35, true, (763371/1000000)⟩⟩, ⟨.polynomial 53, [104, 19], ⟨89, true, (713961/1000000)⟩⟩]
def state44 : List Endpoint := [⟨89, true, (713961/1000000)⟩, ⟨35, true, (763371/1000000)⟩, ⟨367, true, (163521/1000000)⟩, ⟨237, true, (44727/250000)⟩, ⟨478, true, (13297/100000)⟩, ⟨167, true, (58797/500000)⟩, ⟨267, true, (152111/1000000)⟩, ⟨127, true, (77929/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [90, 5], ⟨124, true, (179361/250000)⟩⟩, ⟨.polynomial 55, [18, 109, 55], ⟨25, true, (389009/1000000)⟩⟩, ⟨.polynomial 94, [84, 18, 110], ⟨356, false, (284577/500000)⟩⟩, ⟨.polynomial 56, [19, 60, 53], ⟨39, true, (5487/10000)⟩⟩, ⟨.polynomial 95, [114, 111, 12], ⟨14, true, (19139/50000)⟩⟩, ⟨.polynomial 57, [114, 57, 9], ⟨48, true, (53497/125000)⟩⟩, ⟨.polynomial 58, [111, 63, 25], ⟨79, true, (76959/200000)⟩⟩, ⟨.polynomial 105, [10, 106, 101], ⟨235, true, (91227/250000)⟩⟩]
def state45 : List Endpoint := [⟨235, true, (91227/250000)⟩, ⟨79, true, (76959/200000)⟩, ⟨48, true, (53497/125000)⟩, ⟨14, true, (19139/50000)⟩, ⟨39, true, (5487/10000)⟩, ⟨356, false, (284577/500000)⟩, ⟨25, true, (389009/1000000)⟩, ⟨124, true, (179361/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 80, [109, 40, 53], ⟨249, true, (503463/1000000)⟩⟩, ⟨.polynomial 60, [107, 106, 36], ⟨129, true, (39751/125000)⟩⟩, ⟨.polynomial 106, [104, 12, 63], ⟨356, true, (230527/500000)⟩⟩, ⟨.polynomial 61, [105, 103, 32], ⟨359, true, (185417/500000)⟩⟩, ⟨.polynomial 62, [21, 104, 99], ⟨389, true, (38069/125000)⟩⟩, ⟨.polynomial 63, [103, 17, 33], ⟨468, true, (340081/1000000)⟩⟩, ⟨.polynomial 107, [67, 69, 34], ⟨568, true, (483583/1000000)⟩⟩, ⟨.polynomial 3, [103, 27, 102], ⟨189, true, (211619/500000)⟩⟩]
def state46 : List Endpoint := [⟨189, true, (211619/500000)⟩, ⟨568, true, (483583/1000000)⟩, ⟨468, true, (340081/1000000)⟩, ⟨389, true, (38069/125000)⟩, ⟨359, true, (185417/500000)⟩, ⟨356, true, (230527/500000)⟩, ⟨129, true, (39751/125000)⟩, ⟨249, true, (503463/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨189, true, (211619/500000)⟩, ⟨568, true, (483583/1000000)⟩, ⟨468, true, (340081/1000000)⟩, ⟨389, true, (38069/125000)⟩, ⟨359, true, (185417/500000)⟩, ⟨356, true, (230527/500000)⟩, ⟨129, true, (39751/125000)⟩, ⟨249, true, (503463/1000000)⟩, ⟨235, true, (91227/250000)⟩, ⟨79, true, (76959/200000)⟩, ⟨48, true, (53497/125000)⟩, ⟨14, true, (19139/50000)⟩, ⟨39, true, (5487/10000)⟩, ⟨356, false, (284577/500000)⟩, ⟨25, true, (389009/1000000)⟩, ⟨124, true, (179361/250000)⟩, ⟨89, true, (713961/1000000)⟩, ⟨35, true, (763371/1000000)⟩, ⟨367, true, (163521/1000000)⟩, ⟨237, true, (44727/250000)⟩, ⟨167, true, (58797/500000)⟩, ⟨267, true, (152111/1000000)⟩, ⟨127, true, (77929/200000)⟩, ⟨378, true, (14819/125000)⟩, ⟨169, false, (8583/31250)⟩, ⟨569, true, (81461/500000)⟩, ⟨179, true, (118619/500000)⟩, ⟨568, false, (592063/1000000)⟩, ⟨369, false, (415551/1000000)⟩, ⟨689, true, (202299/500000)⟩, ⟨679, true, (3641/20000)⟩, ⟨678, true, (114111/1000000)⟩, ⟨137, false, (1637/5000)⟩, ⟨37, false, (187837/500000)⟩, ⟨368, true, (81373/500000)⟩, ⟨169, true, (16501/125000)⟩, ⟨279, false, (55523/125000)⟩, ⟨135, false, (421449/500000)⟩, ⟨358, true, (143331/1000000)⟩, ⟨139, false, (603101/1000000)⟩, ⟨123, true, (35469/100000)⟩, ⟨567, false, (151959/500000)⟩, ⟨57, true, (390533/1000000)⟩, ⟨45, true, (470739/1000000)⟩, ⟨57, false, (244959/500000)⟩, ⟨34, true, (505309/1000000)⟩, ⟨24, true, (374647/1000000)⟩, ⟨14, false, (165677/250000)⟩, ⟨28, true, (141243/1000000)⟩, ⟨37, true, (276289/1000000)⟩, ⟨259, true, (268129/1000000)⟩, ⟨15, true, (17899/100000)⟩, ⟨78, true, (101003/500000)⟩, ⟨127, false, (51789/100000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨289, false, (2630281353/3125000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (60027404931/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (327538547127/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 34, 35, 36, 39, 41, 42, 43, 45, 46, 47, 50, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 67, 68, 84, 85, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 64, [46, 88, 14, 90, 61], ⟨26, true, (115657/1000000)⟩⟩, ⟨.polynomial 65, [18, 86, 50, 89, 45], ⟨36, true, (49339/250000)⟩⟩, ⟨.polynomial 10, [13, 84, 91, 17, 70], ⟨147, true, (19301/100000)⟩⟩, ⟨.polynomial 68, [20, 76, 46, 41, 63], ⟨345, true, (159109/1000000)⟩⟩, ⟨.polynomial 11, [21, 75, 55, 8, 41], ⟨59, true, (40743/250000)⟩⟩, ⟨.polynomial 83, [20, 25, 85, 2, 58], ⟨146, true, (39513/200000)⟩⟩, ⟨.polynomial 108, [94, 37, 91, 7, 47], ⟨68, true, (11431/62500)⟩⟩, ⟨.polynomial 84, [95, 36, 0, 32, 34], ⟨69, true, (56941/500000)⟩⟩]
def state47 : List Endpoint := [⟨69, true, (56941/500000)⟩, ⟨68, true, (11431/62500)⟩, ⟨146, true, (39513/200000)⟩, ⟨59, true, (40743/250000)⟩, ⟨345, true, (159109/1000000)⟩, ⟨147, true, (19301/100000)⟩, ⟨36, true, (49339/250000)⟩, ⟨26, true, (115657/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 70, [50, 31, 60, 84, 41], ⟨578, true, (2707/15625)⟩⟩, ⟨.polynomial 14, [51, 83, 18, 85, 42], ⟨579, true, (2999/15625)⟩⟩, ⟨.polynomial 96, [29, 36, 32, 84, 42], ⟨279, true, (240319/1000000)⟩⟩, ⟨.polynomial 15, [59, 14, 27, 95, 68], ⟨38, true, (129993/1000000)⟩⟩, ⟨.polynomial 18, [52, 102, 87, 58, 92, 57, 59], ⟨236, true, (173261/1000000)⟩⟩, ⟨.polynomial 23, [90, 92, 84, 0, 17, 93, 52], ⟨256, true, (23019/125000)⟩⟩, ⟨.polynomial 72, [57, 93, 102, 21, 104, 64, 79], ⟨456, true, (147359/500000)⟩⟩, ⟨.polynomial 87, [103, 4, 100, 65, 57, 94, 80], ⟨567, true, (42653/200000)⟩⟩]
def state48 : List Endpoint := [⟨567, true, (42653/200000)⟩, ⟨456, true, (147359/500000)⟩, ⟨256, true, (23019/125000)⟩, ⟨236, true, (173261/1000000)⟩, ⟨38, true, (129993/1000000)⟩, ⟨279, true, (240319/1000000)⟩, ⟨579, true, (2999/15625)⟩, ⟨578, true, (2707/15625)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 73, [101, 54, 47, 33, 9, 92, 29], ⟨78, true, (41271/200000)⟩⟩, ⟨.polynomial 88, [88, 15, 103, 22, 12, 92, 45], ⟨15, true, (11489/62500)⟩⟩, ⟨.polynomial 99, [61, 41, 91, 67, 28, 94, 78], ⟨347, true, (139389/1000000)⟩⟩, ⟨.polynomial 27, [100, 93, 90, 38, 25, 95, 51], ⟨259, true, (277561/1000000)⟩⟩, ⟨.polynomial 28, [66, 94, 102, 32, 109, 103, 76], ⟨27, true, (191289/1000000)⟩⟩, ⟨.polynomial 109, [38, 56, 25, 108, 16, 96, 83], ⟨156, true, (23177/125000)⟩⟩, ⟨.polynomial 75, [39, 53, 98, 15, 64, 56, 49], ⟨37, true, (141603/500000)⟩⟩, ⟨.polynomial 89, [114, 52, 107, 15, 11, 102, 51], ⟨28, true, (145127/1000000)⟩⟩]
def state49 : List Endpoint := [⟨28, true, (145127/1000000)⟩, ⟨37, true, (141603/500000)⟩, ⟨156, true, (23177/125000)⟩, ⟨27, true, (191289/1000000)⟩, ⟨259, true, (277561/1000000)⟩, ⟨347, true, (139389/1000000)⟩, ⟨15, true, (11489/62500)⟩, ⟨78, true, (41271/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨28, true, (145127/1000000)⟩, ⟨37, true, (141603/500000)⟩, ⟨156, true, (23177/125000)⟩, ⟨27, true, (191289/1000000)⟩, ⟨259, true, (277561/1000000)⟩, ⟨347, true, (139389/1000000)⟩, ⟨15, true, (11489/62500)⟩, ⟨78, true, (41271/200000)⟩, ⟨567, true, (42653/200000)⟩, ⟨456, true, (147359/500000)⟩, ⟨256, true, (23019/125000)⟩, ⟨236, true, (173261/1000000)⟩, ⟨279, true, (240319/1000000)⟩, ⟨579, true, (2999/15625)⟩, ⟨578, true, (2707/15625)⟩, ⟨69, true, (56941/500000)⟩, ⟨146, true, (39513/200000)⟩, ⟨59, true, (40743/250000)⟩, ⟨345, true, (159109/1000000)⟩, ⟨36, true, (49339/250000)⟩, ⟨26, true, (115657/1000000)⟩, ⟨189, true, (211619/500000)⟩, ⟨468, true, (340081/1000000)⟩, ⟨389, true, (38069/125000)⟩, ⟨129, true, (39751/125000)⟩, ⟨235, true, (91227/250000)⟩, ⟨79, true, (76959/200000)⟩, ⟨48, true, (53497/125000)⟩, ⟨124, true, (179361/250000)⟩, ⟨367, true, (163521/1000000)⟩, ⟨167, true, (58797/500000)⟩, ⟨267, true, (152111/1000000)⟩, ⟨378, true, (14819/125000)⟩, ⟨169, false, (8583/31250)⟩, ⟨569, true, (81461/500000)⟩, ⟨179, true, (118619/500000)⟩, ⟨369, false, (415551/1000000)⟩, ⟨689, true, (202299/500000)⟩, ⟨679, true, (3641/20000)⟩, ⟨279, false, (55523/125000)⟩, ⟨45, true, (470739/1000000)⟩, ⟨24, true, (374647/1000000)⟩, ⟨127, false, (51789/100000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨359, false, (270741/500000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨124, false, (82293737669/100000000000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨39, false, (101403383549/125000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨12, false, (105460884927/500000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨24, false, (265065633839/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 26, 27, 30, 32, 33, 34, 39, 42, 44, 45, 47, 48, 49, 50, 52, 53, 54, 60, 67, 70, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 76, [40, 37, 61, 15, 27, 34, 48], ⟨469, true, (6223/20000)⟩⟩, ⟨.polynomial 110, [78, 58, 71, 27, 1, 63, 40], ⟨38, true, (65211/500000)⟩⟩, ⟨.polynomial 90, [42, 59, 63, 28, 29, 15, 50], ⟨479, true, (185819/1000000)⟩⟩, ⟨.polynomial 100, [44, 57, 50], ⟨14, false, (659213/1000000)⟩⟩, ⟨.polynomial 31, [7, 79, 73], ⟨24, true, (377289/1000000)⟩⟩, ⟨.polynomial 32, [25, 79, 15], ⟨25, true, (392809/1000000)⟩⟩, ⟨.polynomial 102, [7, 81, 11], ⟨34, true, (103119/200000)⟩⟩, ⟨.polynomial 111, [59, 26, 81], ⟨356, false, (568851/1000000)⟩⟩]
def state50 : List Endpoint := [⟨356, false, (568851/1000000)⟩, ⟨34, true, (103119/200000)⟩, ⟨25, true, (392809/1000000)⟩, ⟨24, true, (377289/1000000)⟩, ⟨14, false, (659213/1000000)⟩, ⟨479, true, (185819/1000000)⟩, ⟨38, true, (65211/500000)⟩, ⟨469, true, (6223/20000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 103, [60, 9, 72], ⟨57, false, (483001/1000000)⟩⟩, ⟨.polynomial 33, [28, 82, 72], ⟨13, true, (95839/250000)⟩⟩, ⟨.polynomial 34, [86, 84, 19], ⟨45, true, (240359/500000)⟩⟩, ⟨.polynomial 35, [87, 84, 27], ⟨14, true, (76713/200000)⟩⟩, ⟨.polynomial 37, [86, 83, 20], ⟨57, true, (79853/200000)⟩⟩, ⟨.polynomial 37, [87, 4, 84], ⟨567, false, (297001/1000000)⟩⟩, ⟨.polynomial 92, [1, 21, 28], ⟨58, true, (194717/250000)⟩⟩, ⟨.polynomial 92, [2, 63, 22], ⟨578, false, (66157/250000)⟩⟩]
def state51 : List Endpoint := [⟨578, false, (66157/250000)⟩, ⟨58, true, (194717/250000)⟩, ⟨567, false, (297001/1000000)⟩, ⟨57, true, (79853/200000)⟩, ⟨14, true, (76713/200000)⟩, ⟨45, true, (240359/500000)⟩, ⟨13, true, (95839/250000)⟩, ⟨57, false, (483001/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 39, [87, 31, 54], ⟨79, true, (97233/250000)⟩⟩, ⟨.polynomial 40, [28, 85, 80], ⟨123, true, (359261/1000000)⟩⟩, ⟨.polynomial 93, [87, 30, 15], ⟨249, true, (259569/500000)⟩⟩, ⟨.polynomial 104, [83, 48, 27], ⟨356, true, (234893/500000)⟩⟩, ⟨.polynomial 45, [84, 82, 33], ⟨359, true, (23621/62500)⟩⟩, ⟨.polynomial 78, [84, 57, 54], ⟨139, false, (597207/1000000)⟩⟩, ⟨.polynomial 50, [45, 66], ⟨358, true, (2867/20000)⟩⟩, ⟨.polynomial 112, [2, 15], ⟨569, true, (8389/50000)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (8389/50000)⟩, ⟨358, true, (2867/20000)⟩, ⟨139, false, (597207/1000000)⟩, ⟨359, true, (23621/62500)⟩, ⟨356, true, (234893/500000)⟩, ⟨249, true, (259569/500000)⟩, ⟨123, true, (359261/1000000)⟩, ⟨79, true, (97233/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 79, [42], ⟨135, false, (840891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [81, 94, 100, 28, 13, 53], ⟨147, true, (48287/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [81, 36, 100, 46, 98, 50, 85], ⟨169, true, (2063/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [80, 94, 42, 47, 25, 97, 50], ⟨368, true, (16429/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [80, 92, 15, 29, 80], ⟨37, false, (183471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [81, 93, 16, 30, 81], ⟨357, false, (5523/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [82, 94, 17, 31, 20, 5], ⟨137, false, (158813/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 95, 18, 32, 37, 96], ⟨157, true, (64401/200000)⟩⟩]
def state53 : List Endpoint := [⟨157, true, (64401/200000)⟩, ⟨137, false, (158813/500000)⟩, ⟨357, false, (5523/31250)⟩, ⟨37, false, (183471/500000)⟩, ⟨368, true, (16429/100000)⟩, ⟨169, true, (2063/15625)⟩, ⟨147, true, (48287/250000)⟩, ⟨135, false, (840891/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [84, 96, 19, 33, 49, 11], ⟨579, true, (193263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 96, 106, 52, 40, 65, 91], ⟨678, true, (287/2500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 97, 107, 53, 17, 96, 69], ⟨679, true, (93741/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [84, 44, 109, 111, 30, 29], ⟨26, true, (116633/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [27, 44, 107, 110, 21, 43], ⟨68, true, (1897/10000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [28, 45, 108, 111, 89, 7], ⟨356, false, (562363/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [29, 46, 109, 112, 88, 17, 100], ⟨369, false, (408153/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [30, 47, 110, 113, 87, 23], ⟨568, false, (23443/40000)⟩⟩]
def state54 : List Endpoint := [⟨568, false, (23443/40000)⟩, ⟨369, false, (408153/1000000)⟩, ⟨356, false, (562363/1000000)⟩, ⟨68, true, (1897/10000)⟩, ⟨26, true, (116633/1000000)⟩, ⟨679, true, (93741/500000)⟩, ⟨678, true, (287/2500)⟩, ⟨579, true, (193263/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨568, false, (23443/40000)⟩, ⟨369, false, (408153/1000000)⟩, ⟨356, false, (562363/1000000)⟩, ⟨68, true, (1897/10000)⟩, ⟨26, true, (116633/1000000)⟩, ⟨679, true, (93741/500000)⟩, ⟨678, true, (287/2500)⟩, ⟨579, true, (193263/1000000)⟩, ⟨157, true, (64401/200000)⟩, ⟨137, false, (158813/500000)⟩, ⟨37, false, (183471/500000)⟩, ⟨368, true, (16429/100000)⟩, ⟨169, true, (2063/15625)⟩, ⟨147, true, (48287/250000)⟩, ⟨569, true, (8389/50000)⟩, ⟨358, true, (2867/20000)⟩, ⟨139, false, (597207/1000000)⟩, ⟨356, true, (234893/500000)⟩, ⟨249, true, (259569/500000)⟩, ⟨123, true, (359261/1000000)⟩, ⟨58, true, (194717/250000)⟩, ⟨567, false, (297001/1000000)⟩, ⟨57, true, (79853/200000)⟩, ⟨45, true, (240359/500000)⟩, ⟨57, false, (483001/1000000)⟩, ⟨34, true, (103119/200000)⟩, ⟨24, true, (377289/1000000)⟩, ⟨14, false, (659213/1000000)⟩, ⟨479, true, (185819/1000000)⟩, ⟨469, true, (6223/20000)⟩, ⟨37, true, (141603/500000)⟩, ⟨156, true, (23177/125000)⟩, ⟨259, true, (277561/1000000)⟩, ⟨347, true, (139389/1000000)⟩, ⟨78, true, (41271/200000)⟩, ⟨567, true, (42653/200000)⟩, ⟨256, true, (23019/125000)⟩, ⟨279, true, (240319/1000000)⟩, ⟨578, true, (2707/15625)⟩, ⟨69, true, (56941/500000)⟩, ⟨189, true, (211619/500000)⟩, ⟨468, true, (340081/1000000)⟩, ⟨389, true, (38069/125000)⟩, ⟨129, true, (39751/125000)⟩, ⟨235, true, (91227/250000)⟩, ⟨124, true, (179361/250000)⟩, ⟨367, true, (163521/1000000)⟩, ⟨167, true, (58797/500000)⟩, ⟨267, true, (152111/1000000)⟩, ⟨127, false, (51789/100000)⟩, ⟨158, false, (49667178123/62500000000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨45, false, (614052041203/1000000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 25, 26, 27, 29, 31, 33, 35, 36, 37, 39, 41, 42, 44, 45, 47, 48, 50, 52, 54, 55, 61, 62, 63, 64, 65, 68, 69, 70, 71, 82, 83, 85, 86, 88, 89, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [53, 38, 34, 22, 74, 61, 40], ⟨179, true, (244511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 29, 38, 72, 73, 69, 43], ⟨378, true, (118557/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [51, 49, 50, 72, 47, 15], ⟨146, true, (197589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 31, 67, 36, 22, 48, 46], ⟨127, true, (78339/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 32, 68, 37, 69, 1, 16], ⟨167, true, (5897/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [7, 40, 51, 71, 73, 68, 46], ⟨478, true, (6693/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [56, 66, 44, 14, 50, 25, 78], ⟨237, true, (45717/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 67, 45, 15, 24, 72, 18], ⟨367, true, (165981/1000000)⟩⟩]
def state55 : List Endpoint := [⟨367, true, (165981/1000000)⟩, ⟨237, true, (45717/250000)⟩, ⟨478, true, (6693/50000)⟩, ⟨167, true, (5897/50000)⟩, ⟨127, true, (78339/200000)⟩, ⟨146, true, (197589/1000000)⟩, ⟨378, true, (118557/1000000)⟩, ⟨179, true, (244511/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [8, 14, 46, 43, 28, 11], ⟨78, true, (652/3125)⟩⟩, ⟨.polynomial 55, [13, 84, 45], ⟨25, true, (78757/200000)⟩⟩, ⟨.polynomial 113, [40, 32, 76], ⟨35, true, (775471/1000000)⟩⟩, ⟨.polynomial 57, [87, 2, 5], ⟨48, true, (871/2000)⟩⟩, ⟨.polynomial 58, [85, 51, 17], ⟨79, true, (98591/250000)⟩⟩, ⟨.polynomial 60, [83, 82, 25], ⟨129, true, (19877/62500)⟩⟩, ⟨.polynomial 81, [47, 6, 76], ⟨346, true, (39837/100000)⟩⟩, ⟨.polynomial 106, [81, 7, 50], ⟨356, true, (236123/500000)⟩⟩]
def state56 : List Endpoint := [⟨356, true, (236123/500000)⟩, ⟨346, true, (39837/100000)⟩, ⟨129, true, (19877/62500)⟩, ⟨79, true, (98591/250000)⟩, ⟨48, true, (871/2000)⟩, ⟨35, true, (775471/1000000)⟩, ⟨25, true, (78757/200000)⟩, ⟨78, true, (652/3125)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 61, [82, 80, 23], ⟨359, true, (379263/1000000)⟩⟩, ⟨.polynomial 62, [15, 81, 76], ⟨389, true, (304557/1000000)⟩⟩, ⟨.polynomial 63, [80, 12, 24], ⟨468, true, (17083/50000)⟩⟩, ⟨.polynomial 107, [54, 57, 25], ⟨568, true, (501313/1000000)⟩⟩, ⟨.polynomial 64, [46, 95, 10, 97, 74], ⟨26, true, (116781/1000000)⟩⟩, ⟨.polynomial 65, [10, 94, 51, 96, 45], ⟨36, true, (50961/250000)⟩⟩, ⟨.polynomial 114, [97, 17, 95, 53, 43], ⟨16, true, (94989/1000000)⟩⟩, ⟨.polynomial 108, [98, 29, 96, 3, 44], ⟨68, true, (192923/1000000)⟩⟩]
def state57 : List Endpoint := [⟨68, true, (192923/1000000)⟩, ⟨16, true, (94989/1000000)⟩, ⟨36, true, (50961/250000)⟩, ⟨26, true, (116781/1000000)⟩, ⟨568, true, (501313/1000000)⟩, ⟨468, true, (17083/50000)⟩, ⟨389, true, (304557/1000000)⟩, ⟨359, true, (379263/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨68, true, (192923/1000000)⟩, ⟨16, true, (94989/1000000)⟩, ⟨36, true, (50961/250000)⟩, ⟨26, true, (116781/1000000)⟩, ⟨468, true, (17083/50000)⟩, ⟨389, true, (304557/1000000)⟩, ⟨359, true, (379263/1000000)⟩, ⟨356, true, (236123/500000)⟩, ⟨346, true, (39837/100000)⟩, ⟨129, true, (19877/62500)⟩, ⟨79, true, (98591/250000)⟩, ⟨48, true, (871/2000)⟩, ⟨35, true, (775471/1000000)⟩, ⟨78, true, (652/3125)⟩, ⟨237, true, (45717/250000)⟩, ⟨127, true, (78339/200000)⟩, ⟨378, true, (118557/1000000)⟩, ⟨179, true, (244511/1000000)⟩, ⟨568, false, (23443/40000)⟩, ⟨369, false, (408153/1000000)⟩, ⟨356, false, (562363/1000000)⟩, ⟨679, true, (93741/500000)⟩, ⟨678, true, (287/2500)⟩, ⟨137, false, (158813/500000)⟩, ⟨37, false, (183471/500000)⟩, ⟨368, true, (16429/100000)⟩, ⟨169, true, (2063/15625)⟩, ⟨569, true, (8389/50000)⟩, ⟨358, true, (2867/20000)⟩, ⟨139, false, (597207/1000000)⟩, ⟨249, true, (259569/500000)⟩, ⟨123, true, (359261/1000000)⟩, ⟨57, true, (79853/200000)⟩, ⟨45, true, (240359/500000)⟩, ⟨34, true, (103119/200000)⟩, ⟨24, true, (377289/1000000)⟩, ⟨14, false, (659213/1000000)⟩, ⟨469, true, (6223/20000)⟩, ⟨37, true, (141603/500000)⟩, ⟨259, true, (277561/1000000)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨29, false, (392024190817/1000000000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (81266023/125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 22, 23, 24, 25, 26, 29, 30, 33, 34, 35, 36, 38, 39, 40, 42, 43, 46, 47, 49, 50, 51, 53, 54, 56, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 115, [8, 26, 52, 37, 19], ⟨146, true, (49941/250000)⟩⟩, ⟨.polynomial 116, [8, 27, 53, 28, 20], ⟨156, true, (95497/500000)⟩⟩, ⟨.polynomial 70, [34, 18, 15, 55, 26], ⟨578, true, (181879/1000000)⟩⟩, ⟨.polynomial 14, [35, 54, 13, 56, 27], ⟨579, true, (100571/500000)⟩⟩, ⟨.polynomial 96, [18, 21, 19, 55, 27], ⟨279, true, (12773/50000)⟩⟩, ⟨.polynomial 18, [36, 68, 57, 40, 62, 39, 41], ⟨236, true, (176649/1000000)⟩⟩, ⟨.polynomial 23, [60, 62, 55, 0, 12, 63, 35], ⟨256, true, (18781/100000)⟩⟩, ⟨.polynomial 72, [40, 63, 69, 37, 70, 46, 52], ⟨456, true, (303041/1000000)⟩⟩]
def state58 : List Endpoint := [⟨456, true, (303041/1000000)⟩, ⟨256, true, (18781/100000)⟩, ⟨236, true, (176649/1000000)⟩, ⟨279, true, (12773/50000)⟩, ⟨579, true, (100571/500000)⟩, ⟨578, true, (181879/1000000)⟩, ⟨156, true, (95497/500000)⟩, ⟨146, true, (49941/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 87, [70, 3, 68, 47, 40, 64, 53], ⟨567, true, (110583/500000)⟩⟩, ⟨.polynomial 73, [69, 37, 31, 21, 9, 62, 29], ⟨78, true, (106957/500000)⟩⟩, ⟨.polynomial 99, [43, 26, 60, 48, 21, 63, 52], ⟨347, true, (28459/200000)⟩⟩, ⟨.polynomial 75, [23, 33, 64, 11, 43, 36, 29], ⟨37, true, (58887/200000)⟩⟩, ⟨.polynomial 117, [4, 59, 16, 8, 62, 33, 30], ⟨479, true, (39019/200000)⟩⟩, ⟨.polynomial 103, [57, 1, 66], ⟨57, false, (117943/250000)⟩⟩, ⟨.polynomial 37, [76, 74, 5], ⟨57, true, (203583/500000)⟩⟩, ⟨.polynomial 118, [77, 57, 15], ⟨568, false, (23373/40000)⟩⟩]
def state59 : List Endpoint := [⟨568, false, (23373/40000)⟩, ⟨57, true, (203583/500000)⟩, ⟨57, false, (117943/250000)⟩, ⟨479, true, (39019/200000)⟩, ⟨37, true, (58887/200000)⟩, ⟨347, true, (28459/200000)⟩, ⟨78, true, (106957/500000)⟩, ⟨567, true, (110583/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨568, false, (23373/40000)⟩, ⟨57, true, (203583/500000)⟩, ⟨57, false, (117943/250000)⟩, ⟨479, true, (39019/200000)⟩, ⟨37, true, (58887/200000)⟩, ⟨347, true, (28459/200000)⟩, ⟨78, true, (106957/500000)⟩, ⟨567, true, (110583/500000)⟩, ⟨256, true, (18781/100000)⟩, ⟨279, true, (12773/50000)⟩, ⟨578, true, (181879/1000000)⟩, ⟨156, true, (95497/500000)⟩, ⟨146, true, (49941/250000)⟩, ⟨16, true, (94989/1000000)⟩, ⟨36, true, (50961/250000)⟩, ⟨26, true, (116781/1000000)⟩, ⟨389, true, (304557/1000000)⟩, ⟨129, true, (19877/62500)⟩, ⟨378, true, (118557/1000000)⟩, ⟨678, true, (287/2500)⟩, ⟨349, false, (76018620103/125000000000)⟩, ⟨249, false, (601413891/781250000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨35, false, (859207/1000000)⟩, ⟨25, false, (536114949769/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 18, 19, 21, 25, 32, 38, 56, 57, 58, 59, 60, 62, 64, 65, 67, 68, 69, 71, 74, 75, 76, 77, 78] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 92, [1, 22, 10], ⟨78, false, (281203/1000000)⟩⟩, ⟨.polynomial 92, [2, 7, 11], ⟨58, true, (802959/1000000)⟩⟩, ⟨.polynomial 46, [9, 2, 21], ⟨578, false, (248359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [28, 11, 39, 18, 38, 20, 30], ⟨169, true, (33009/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [28, 34, 5, 8, 28], ⟨37, false, (359041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [28, 34, 18, 19, 11, 23, 31], ⟨678, true, (116073/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [8, 13, 40, 42, 4, 12], ⟨68, true, (40091/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [9, 14, 41, 43, 29, 4], ⟨568, false, (72013/125000)⟩⟩]
def state60 : List Endpoint := [⟨568, false, (72013/125000)⟩, ⟨68, true, (40091/200000)⟩, ⟨678, true, (116073/1000000)⟩, ⟨37, false, (359041/1000000)⟩, ⟨169, true, (33009/250000)⟩, ⟨578, false, (248359/1000000)⟩, ⟨58, true, (802959/1000000)⟩, ⟨78, false, (281203/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [29, 11, 17, 40, 41, 39, 24], ⟨378, true, (59279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 12, 37, 14, 38, 21, 5], ⟨167, true, (5923/50000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [2, 4, 20, 17, 8, 3], ⟨78, true, (28133/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 5,6, true⟩, [3, 5, 21, 18, 3], ⟨567, false, (34769/125000)⟩⟩, ⟨.polynomial 113, [16, 13, 42], ⟨35, true, (794601/1000000)⟩⟩, ⟨.polynomial 119, [14, 2, 23], ⟨58, true, (814109/1000000)⟩⟩, ⟨.polynomial 119, [36, 3, 24], ⟨57, false, (92661/200000)⟩⟩, ⟨.polynomial 107, [22, 25, 9], ⟨568, true, (259559/500000)⟩⟩]
def state61 : List Endpoint := [⟨568, true, (259559/500000)⟩, ⟨57, false, (92661/200000)⟩, ⟨58, true, (814109/1000000)⟩, ⟨35, true, (794601/1000000)⟩, ⟨567, false, (34769/125000)⟩, ⟨78, true, (28133/125000)⟩, ⟨167, true, (5923/50000)⟩, ⟨378, true, (59279/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 65, [3, 50, 20, 52, 1], ⟨36, true, (54651/250000)⟩⟩, ⟨.polynomial 114, [53, 7, 51, 28, 5], ⟨16, true, (20693/200000)⟩⟩, ⟨.polynomial 108, [54, 12, 52, 2, 6], ⟨68, true, (1699/8000)⟩⟩, ⟨.polynomial 70, [20, 10, 8, 49, 14], ⟨578, true, (96373/500000)⟩⟩, ⟨.polynomial 120, [21, 14, 54, 0, 19], ⟨567, true, (57953/250000)⟩⟩, ⟨.polynomial 121, [7, 15, 2, 1, 13], ⟨78, true, (235079/1000000)⟩⟩, ⟨.polynomial 37, [58, 56, 1], ⟨57, true, (104453/250000)⟩⟩, ⟨.polynomial 92, [45, 1, 3], ⟨57, false, (442423/1000000)⟩⟩]
def state62 : List Endpoint := [⟨57, false, (442423/1000000)⟩, ⟨57, true, (104453/250000)⟩, ⟨78, true, (235079/1000000)⟩, ⟨567, true, (57953/250000)⟩, ⟨578, true, (96373/500000)⟩, ⟨68, true, (1699/8000)⟩, ⟨16, true, (20693/200000)⟩, ⟨36, true, (54651/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨57, false, (442423/1000000)⟩, ⟨57, true, (104453/250000)⟩, ⟨78, true, (235079/1000000)⟩, ⟨567, true, (57953/250000)⟩, ⟨578, true, (96373/500000)⟩, ⟨16, true, (20693/200000)⟩, ⟨36, true, (54651/250000)⟩, ⟨378, true, (59279/500000)⟩, ⟨58, false, (870247041441/1000000000000)⟩, ⟨13, false, (592577024553/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 6, 7, 15, 46, 47, 50, 53, 58, 60] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 92, [1, 8, 4], ⟨78, false, (25969/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [10, 12, 6, 7, 3, 8, 11], ⟨678, true, (1497/12500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 7,8, false⟩, [2, 5, 14, 15, 1, 6], ⟨678, false, (109997/1000000)⟩⟩]
def state63 : List Endpoint := [⟨678, false, (109997/1000000)⟩, ⟨678, true, (1497/12500)⟩, ⟨78, false, (25969/100000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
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
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 1) (u := 0) (low := (1497/12500)) (high := (109997/1000000))
    hstate63 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨9,(972471/2000000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨1,(152913/500000),true⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppmpll
