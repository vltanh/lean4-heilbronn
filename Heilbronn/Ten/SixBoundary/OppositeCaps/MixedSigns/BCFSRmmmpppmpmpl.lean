module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpppmpmp

/-! The scalar contradiction of the BC/FS route Rmmmpppmpmpl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpppmpmpl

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

open MixedSigns.BC_FS (base)

def splitBox : Box := [((130637/1000000),(464067/1000000)), ((125939/1000000),(236383/500000)), ((600437/1000000),(104517/125000)), ((436937/1000000),(192931/250000)), ((227047/500000),(104517/125000)), ((55667/100000),(217271/250000)), ((267881/1000000),(117901/200000)), ((9351/62500),(209173/500000)), ((67921/250000),(961057/2000000)), ((566371/1000000),(434859/500000)), ((831971/1000000),1), ((204183/1000000),(53897/100000)), ((125939/1000000),(248497/500000)), ((4039/5000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-46876671419/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((91067913449/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-38409454857/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-98241869897/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-221397575333/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-46501901649/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-19925954043/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-13548159567/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-161588791731/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11016244057/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-11277418731/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((92711292331/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2424665847/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,0,9) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨179, false, (53338853457/250000000000)⟩, ⟨167, false, (380144409279/1000000000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨139, false, (32367291143/50000000000)⟩, ⟨359, false, (710197/1000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨124, false, (10710282237/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨235, false, (710197/1000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨38, false, (65837011851/125000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨34, false, (90163761669/125000000000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨23, false, (329578991199/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (37903022303/250000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (6172260877/20000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (76372576637/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3145508531/10000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (53338853457/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((53338853457/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,7) true (380144409279/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 6 7 true
              [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8])] ((380144409279/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (251418291301/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((251418291301/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (67930383961/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((67930383961/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (32765159353/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((32765159353/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (32367291143/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((32367291143/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (710197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((710197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (47843748671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((47843748671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (104517/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((104517/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (95718061819/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((95718061819/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (128124851333/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((128124851333/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (874061/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((874061/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (709179/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((709179/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (413754886477/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((413754886477/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (208959682269/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((208959682269/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (161411465527/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((161411465527/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874061/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874061/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (10710282237/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((10710282237/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (154305212387/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((154305212387/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (710197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((710197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (8307878843/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((8307878843/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (395915753273/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((395915753273/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (65837011851/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((65837011851/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (77180265099/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((77180265099/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (104517/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((104517/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (90163761669/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((90163761669/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (249739295849/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((249739295849/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (829550840151/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((829550840151/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (64139402579/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((64139402579/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (304758384631/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((304758384631/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (329578991199/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((329578991199/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (37903022303/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-37903022303/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (118313160047/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-118313160047/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (496371783543/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-496371783543/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (57069616039/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-57069616039/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (20483/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-20483/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (6172260877/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-6172260877/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (250032154261/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-250032154261/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (76372576637/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-76372576637/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3145508531/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3145508531/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (1,[367]), (-1,[137]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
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
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(1,[35, 16]), (-1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 6 2 1 8 9
def clause : Clause := [[(1,[128, 69]), (-1,[189, 26]), (-1,[289, 16]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(1,[46, 258]), (-1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C113

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    signed_clause hs C113.terms (by
      have h := p.upper_area.1
      norm_num [C113.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 40], ⟨367, false, (118143/500000)⟩⟩, ⟨.polynomial 1, [76, 72, 54], ⟨245, true, (84403/250000)⟩⟩, ⟨.polynomial 2, [6, 58, 35], ⟨378, false, (58663/125000)⟩⟩, ⟨.polynomial 3, [95, 86, 94, 87, 26], ⟨15, true, (57139/500000)⟩⟩, ⟨.polynomial 4, [100, 69, 98, 72, 17], ⟨29, true, (2187/20000)⟩⟩, ⟨.polynomial 5, [81, 76, 80, 77, 23], ⟨126, true, (21799/200000)⟩⟩, ⟨.polynomial 6, [81, 75, 79, 77, 24], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [99, 68, 96, 71, 34], ⟨358, true, (7643/50000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (7643/50000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (21799/200000)⟩, ⟨29, true, (2187/20000)⟩, ⟨15, true, (57139/500000)⟩, ⟨378, false, (58663/125000)⟩, ⟨245, true, (84403/250000)⟩, ⟨367, false, (118143/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [101, 67, 98, 71, 33], ⟨346, true, (23229/200000)⟩⟩, ⟨.polynomial 9, [101, 68, 99, 69, 34], ⟨356, true, (175813/1000000)⟩⟩, ⟨.polynomial 10, [89, 71, 88, 72, 7], ⟨234, true, (10447/100000)⟩⟩, ⟨.polynomial 11, [0, 55, 84, 72, 20], ⟨248, true, (48487/500000)⟩⟩, ⟨.polynomial 12, [0, 62, 85, 63, 30], ⟨489, true, (106609/1000000)⟩⟩, ⟨.polynomial 13, [76, 64, 74, 67, 23], ⟨148, true, (33369/250000)⟩⟩, ⟨.polynomial 14, [106, 84, 100, 95, 44], ⟨357, true, (141081/1000000)⟩⟩, ⟨.polynomial 15, [106, 63, 98, 78, 20], ⟨14, true, (46459/250000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (46459/250000)⟩, ⟨357, true, (141081/1000000)⟩, ⟨148, true, (33369/250000)⟩, ⟨489, true, (106609/1000000)⟩, ⟨248, true, (48487/500000)⟩, ⟨234, true, (10447/100000)⟩, ⟨356, true, (175813/1000000)⟩, ⟨346, true, (23229/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [105, 67, 101, 77, 23], ⟨48, true, (6423/50000)⟩⟩, ⟨.polynomial 17, [95, 4, 82, 78, 21], ⟨248, true, (113621/1000000)⟩⟩, ⟨.polynomial 18, [13, 66, 101, 91, 39], ⟨129, true, (11441/100000)⟩⟩, ⟨.polynomial 19, [96, 52, 84, 75, 23], ⟨279, true, (138087/1000000)⟩⟩, ⟨.polynomial 20, [83, 107, 79, 108, 11, 16, 46], ⟨146, true, (12453/62500)⟩⟩, ⟨.polynomial 21, [84, 107, 70, 113, 83, 17, 43], ⟨137, true, (196179/1000000)⟩⟩, ⟨.polynomial 22, [113, 93, 81, 119, 112, 94, 42], ⟨16, true, (56741/500000)⟩⟩, ⟨.polynomial 23, [70, 18, 105, 96, 6, 16, 34], ⟨46, true, (419/4000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (419/4000)⟩, ⟨16, true, (56741/500000)⟩, ⟨137, true, (196179/1000000)⟩, ⟨146, true, (12453/62500)⟩, ⟨279, true, (138087/1000000)⟩, ⟨129, true, (11441/100000)⟩, ⟨248, true, (113621/1000000)⟩, ⟨48, true, (6423/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [73, 89, 70, 5, 10, 4, 40], ⟨178, true, (107101/1000000)⟩⟩, ⟨.polynomial 25, [23, 84, 96, 88, 100, 85, 44], ⟨456, true, (190969/1000000)⟩⟩, ⟨.polynomial 26, [101, 4, 93, 89, 100, 85, 45], ⟨467, true, (140389/1000000)⟩⟩, ⟨.polynomial 27, [63, 107, 92, 86, 8, 84, 40], ⟨369, true, (3819/31250)⟩⟩, ⟨.polynomial 28, [125, 77, 98, 12, 114, 104, 31], ⟨27, true, (41281/250000)⟩⟩, ⟨.polynomial 29, [116, 78, 69, 13, 115, 8, 32], ⟨67, true, (22729/200000)⟩⟩, ⟨.polynomial 30, [63, 93, 85, 79, 86, 16, 32], ⟨378, true, (20091/125000)⟩⟩, ⟨.polynomial 31, [64, 10, 65, 80, 66, 17, 33], ⟨678, true, (56569/500000)⟩⟩]
def state3 : List Endpoint := [⟨678, true, (56569/500000)⟩, ⟨378, true, (20091/125000)⟩, ⟨67, true, (22729/200000)⟩, ⟨27, true, (41281/250000)⟩, ⟨369, true, (3819/31250)⟩, ⟨467, true, (140389/1000000)⟩, ⟨456, true, (190969/1000000)⟩, ⟨178, true, (107101/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [124, 81, 28, 94, 123, 84, 40], ⟨47, true, (142143/1000000)⟩⟩, ⟨.polynomial 33, [25, 10, 118, 92, 122, 76, 59], ⟨168, true, (31263/200000)⟩⟩, ⟨.polynomial 34, [110, 69, 82, 101, 15, 7, 50], ⟨167, true, (25317/250000)⟩⟩, ⟨.polynomial 35, [130, 11, 110], ⟨24, true, (1163/4000)⟩⟩, ⟨.polynomial 36, [7, 122, 106], ⟨25, true, (87781/250000)⟩⟩, ⟨.polynomial 37, [63, 127, 27], ⟨56, false, (567323/1000000)⟩⟩, ⟨.polynomial 38, [64, 124, 23], ⟨37, false, (120411/200000)⟩⟩, ⟨.polynomial 39, [129, 16, 98], ⟨13, true, (149741/500000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (149741/500000)⟩, ⟨37, false, (120411/200000)⟩, ⟨56, false, (567323/1000000)⟩, ⟨25, true, (87781/250000)⟩, ⟨24, true, (1163/4000)⟩, ⟨167, true, (25317/250000)⟩, ⟨168, true, (31263/200000)⟩, ⟨47, true, (142143/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (149741/500000)⟩, ⟨37, false, (120411/200000)⟩, ⟨56, false, (567323/1000000)⟩, ⟨25, true, (87781/250000)⟩, ⟨24, true, (1163/4000)⟩, ⟨167, true, (25317/250000)⟩, ⟨168, true, (31263/200000)⟩, ⟨47, true, (142143/1000000)⟩, ⟨678, true, (56569/500000)⟩, ⟨378, true, (20091/125000)⟩, ⟨67, true, (22729/200000)⟩, ⟨27, true, (41281/250000)⟩, ⟨369, true, (3819/31250)⟩, ⟨467, true, (140389/1000000)⟩, ⟨456, true, (190969/1000000)⟩, ⟨178, true, (107101/1000000)⟩, ⟨46, true, (419/4000)⟩, ⟨279, true, (138087/1000000)⟩, ⟨129, true, (11441/100000)⟩, ⟨248, true, (113621/1000000)⟩, ⟨48, true, (6423/50000)⟩, ⟨14, true, (46459/250000)⟩, ⟨357, true, (141081/1000000)⟩, ⟨148, true, (33369/250000)⟩, ⟨356, true, (175813/1000000)⟩, ⟨346, true, (23229/200000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (21799/200000)⟩, ⟨15, true, (57139/500000)⟩, ⟨367, false, (118143/500000)⟩, ⟨179, false, (53338853457/250000000000)⟩, ⟨167, false, (380144409279/1000000000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨359, false, (710197/1000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨124, false, (10710282237/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨235, false, (710197/1000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨38, false, (65837011851/125000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨34, false, (90163761669/125000000000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨23, false, (329578991199/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 30, 31, 33, 34, 36, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 77, 78, 79, 80, 81, 82, 85, 88, 89, 90, 91, 92, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 113, 115, 116, 118, 120, 122, 123, 126, 129, 130, 132, 134, 135, 136, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [7, 96, 74], ⟨45, true, (328143/1000000)⟩⟩, ⟨.polynomial 41, [97, 11, 67], ⟨56, true, (59929/200000)⟩⟩, ⟨.polynomial 42, [95, 90, 26], ⟨235, true, (361813/1000000)⟩⟩, ⟨.polynomial 43, [96, 30, 81], ⟨123, true, (58999/200000)⟩⟩, ⟨.polynomial 44, [97, 30, 16], ⟨239, true, (346351/1000000)⟩⟩, ⟨.polynomial 45, [95, 93, 19], ⟨245, true, (376969/1000000)⟩⟩, ⟨.polynomial 46, [96, 92, 19], ⟨247, true, (326389/1000000)⟩⟩, ⟨.polynomial 47, [94, 24, 71], ⟨259, true, (324087/1000000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (324087/1000000)⟩, ⟨247, true, (326389/1000000)⟩, ⟨245, true, (376969/1000000)⟩, ⟨239, true, (346351/1000000)⟩, ⟨123, true, (58999/200000)⟩, ⟨235, true, (361813/1000000)⟩, ⟨56, true, (59929/200000)⟩, ⟨45, true, (328143/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [94, 93, 16], ⟨278, true, (149569/500000)⟩⟩, ⟨.polynomial 49, [31, 85, 73], ⟨359, true, (327081/1000000)⟩⟩, ⟨.polynomial 50, [88, 39, 41], ⟨137, false, (523431/1000000)⟩⟩, ⟨.polynomial 51, [0, 87, 41], ⟨139, false, (643787/1000000)⟩⟩, ⟨.polynomial 52, [21, 88, 74], ⟨389, true, (43341/125000)⟩⟩, ⟨.polynomial 53, [81, 79, 18], ⟨156, true, (71817/250000)⟩⟩, ⟨.polynomial 54, [29, 77, 76], ⟨189, true, (293101/1000000)⟩⟩, ⟨.polynomial 55, [15, 16], ⟨17, true, (123231/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (123231/1000000)⟩, ⟨189, true, (293101/1000000)⟩, ⟨156, true, (71817/250000)⟩, ⟨389, true, (43341/125000)⟩, ⟨139, false, (643787/1000000)⟩, ⟨137, false, (523431/1000000)⟩, ⟨359, true, (327081/1000000)⟩, ⟨278, true, (149569/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [81, 18], ⟨59, true, (4971/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [77, 107, 33, 118, 114, 109, 97], ⟨368, true, (121379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [77, 105, 114, 29, 79, 67], ⟨237, false, (552033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [78, 106, 115, 30, 79, 66], ⟨247, false, (578283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [79, 107, 116, 31, 119, 17], ⟨357, true, (153089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [80, 108, 117, 32, 20, 15], ⟨457, true, (51119/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [81, 109, 118, 33, 43, 113, 55], ⟨147, false, (57279/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [78, 47, 21, 121, 23, 51], ⟨16, true, (24007/200000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (24007/200000)⟩, ⟨147, false, (57279/200000)⟩, ⟨457, true, (51119/500000)⟩, ⟨357, true, (153089/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨237, false, (552033/1000000)⟩, ⟨368, true, (121379/1000000)⟩, ⟨59, true, (4971/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [79, 48, 22, 122, 76, 14], ⟨369, false, (95903/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [79, 103, 1, 123, 45, 105, 48], ⟨468, true, (104437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [77, 4, 122, 33, 121, 96, 93], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [75, 105, 54, 120, 21, 110, 102], ⟨456, true, (213321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [76, 106, 55, 121, 21, 109, 99], ⟨467, true, (15557/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 107, 56, 122, 46, 105, 2], ⟨679, true, (10357/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [78, 108, 57, 123, 114, 17, 15], ⟨689, true, (11343/31250)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [12, 108, 117, 124, 133, 31, 15], ⟨16, true, (66439/500000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (66439/500000)⟩, ⟨689, true, (11343/31250)⟩, ⟨679, true, (10357/100000)⟩, ⟨467, true, (15557/100000)⟩, ⟨456, true, (213321/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (104437/1000000)⟩, ⟨369, false, (95903/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨16, true, (66439/500000)⟩, ⟨689, true, (11343/31250)⟩, ⟨679, true, (10357/100000)⟩, ⟨467, true, (15557/100000)⟩, ⟨456, true, (213321/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (104437/1000000)⟩, ⟨369, false, (95903/250000)⟩, ⟨147, false, (57279/200000)⟩, ⟨357, true, (153089/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨368, true, (121379/1000000)⟩, ⟨59, true, (4971/40000)⟩, ⟨156, true, (71817/250000)⟩, ⟨389, true, (43341/125000)⟩, ⟨139, false, (643787/1000000)⟩, ⟨278, true, (149569/500000)⟩, ⟨259, true, (324087/1000000)⟩, ⟨247, true, (326389/1000000)⟩, ⟨245, true, (376969/1000000)⟩, ⟨239, true, (346351/1000000)⟩, ⟨123, true, (58999/200000)⟩, ⟨235, true, (361813/1000000)⟩, ⟨56, true, (59929/200000)⟩, ⟨25, true, (87781/250000)⟩, ⟨24, true, (1163/4000)⟩, ⟨168, true, (31263/200000)⟩, ⟨369, true, (3819/31250)⟩, ⟨178, true, (107101/1000000)⟩, ⟨46, true, (419/4000)⟩, ⟨279, true, (138087/1000000)⟩, ⟨129, true, (11441/100000)⟩, ⟨248, true, (113621/1000000)⟩, ⟨148, true, (33369/250000)⟩, ⟨356, true, (175813/1000000)⟩, ⟨346, true, (23229/200000)⟩, ⟨15, true, (57139/500000)⟩, ⟨367, false, (118143/500000)⟩, ⟨179, false, (53338853457/250000000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨359, false, (710197/1000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨124, false, (10710282237/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨38, false, (65837011851/125000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨34, false, (90163761669/125000000000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 35, 36, 38, 44, 47, 48, 49, 50, 51, 55, 56, 57, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 108, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [54, 4, 87, 89, 88, 17], ⟨269, true, (6861/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [11, 4, 86, 90, 51, 9], ⟨167, false, (164779/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [12, 5, 87, 91, 33, 75, 7], ⟨169, true, (141467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 75, 33, 21, 94, 83, 17], ⟨378, true, (93873/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [51, 71, 34, 20, 23, 80, 79], ⟨457, true, (61607/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [50, 77, 82, 86, 26, 95, 36], ⟨127, true, (9159/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [48, 74, 83, 15, 84, 19, 3], ⟨167, true, (64443/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [48, 74, 84, 3, 27, 91], ⟨279, true, (29529/200000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (29529/200000)⟩, ⟨167, true, (64443/500000)⟩, ⟨127, true, (9159/50000)⟩, ⟨457, true, (61607/500000)⟩, ⟨378, true, (93873/500000)⟩, ⟨169, true, (141467/1000000)⟩, ⟨167, false, (164779/500000)⟩, ⟨269, true, (6861/50000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 4,1, false⟩, [49, 75, 85, 4, 90, 41, 47], ⟨147, false, (34547/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 80, 83, 4, 34, 33, 109], ⟨27, true, (85507/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 81, 84, 5, 39, 33, 10], ⟨67, true, (903/6250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 82, 85, 6, 46, 45, 89], ⟨367, true, (27783/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 17, 84, 86, 18, 38, 13], ⟨678, true, (20231/125000)⟩⟩, ⟨.polynomial 57, [97, 76], ⟨89, true, (425391/1000000)⟩⟩, ⟨.polynomial 58, [111, 71], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 59, [112, 74], ⟨58, true, (205377/500000)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (205377/500000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨89, true, (425391/1000000)⟩, ⟨678, true, (20231/125000)⟩, ⟨367, true, (27783/250000)⟩, ⟨67, true, (903/6250)⟩, ⟨27, true, (85507/500000)⟩, ⟨147, false, (34547/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 0, [4, 85], ⟨35, true, (355491/500000)⟩⟩, ⟨.polynomial 60, [102, 19], ⟨249, true, (35171/50000)⟩⟩, ⟨.polynomial 61, [103, 20], ⟨289, true, (35171/50000)⟩⟩, ⟨.polynomial 62, [9, 114, 105], ⟨25, true, (178507/500000)⟩⟩, ⟨.polynomial 63, [116, 20, 98], ⟨13, true, (159439/500000)⟩⟩, ⟨.polynomial 64, [117, 114, 32], ⟨38, true, (307379/1000000)⟩⟩, ⟨.polynomial 65, [117, 11, 91], ⟨56, true, (4131/12500)⟩⟩, ⟨.polynomial 66, [115, 22, 50], ⟨239, true, (88107/250000)⟩⟩]
def state11 : List Endpoint := [⟨239, true, (88107/250000)⟩, ⟨56, true, (4131/12500)⟩, ⟨38, true, (307379/1000000)⟩, ⟨13, true, (159439/500000)⟩, ⟨25, true, (178507/500000)⟩, ⟨289, true, (35171/50000)⟩, ⟨249, true, (35171/50000)⟩, ⟨35, true, (355491/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨239, true, (88107/250000)⟩, ⟨56, true, (4131/12500)⟩, ⟨38, true, (307379/1000000)⟩, ⟨13, true, (159439/500000)⟩, ⟨25, true, (178507/500000)⟩, ⟨289, true, (35171/50000)⟩, ⟨249, true, (35171/50000)⟩, ⟨35, true, (355491/500000)⟩, ⟨58, true, (205377/500000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨89, true, (425391/1000000)⟩, ⟨678, true, (20231/125000)⟩, ⟨147, false, (34547/125000)⟩, ⟨279, true, (29529/200000)⟩, ⟨167, true, (64443/500000)⟩, ⟨127, true, (9159/50000)⟩, ⟨457, true, (61607/500000)⟩, ⟨378, true, (93873/500000)⟩, ⟨167, false, (164779/500000)⟩, ⟨467, true, (15557/100000)⟩, ⟨456, true, (213321/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨369, false, (95903/250000)⟩, ⟨357, true, (153089/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨368, true, (121379/1000000)⟩, ⟨59, true, (4971/40000)⟩, ⟨139, false, (643787/1000000)⟩, ⟨235, true, (361813/1000000)⟩, ⟨178, true, (107101/1000000)⟩, ⟨129, true, (11441/100000)⟩, ⟨248, true, (113621/1000000)⟩, ⟨15, true, (57139/500000)⟩, ⟨367, false, (118143/500000)⟩, ⟨179, false, (53338853457/250000000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨124, false, (10710282237/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨34, false, (90163761669/125000000000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 22, 27, 28, 29, 31, 33, 34, 35, 36, 39, 46, 52, 55, 56, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [80, 79, 20], ⟨245, true, (399321/1000000)⟩⟩, ⟨.polynomial 67, [81, 78, 20], ⟨247, true, (34157/100000)⟩⟩, ⟨.polynomial 68, [80, 17, 67], ⟨125, true, (18459/50000)⟩⟩, ⟨.polynomial 69, [81, 16, 65], ⟨259, true, (66729/200000)⟩⟩, ⟨.polynomial 70, [27, 74, 66], ⟨359, true, (339089/1000000)⟩⟩, ⟨.polynomial 2, [22, 75, 66], ⟨389, true, (186873/500000)⟩⟩, ⟨.polynomial 71, [22, 73, 71], ⟨145, true, (154607/500000)⟩⟩, ⟨.polynomial 72, [74, 73, 28], ⟨149, true, (304069/1000000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (304069/1000000)⟩, ⟨145, true, (154607/500000)⟩, ⟨389, true, (186873/500000)⟩, ⟨359, true, (339089/1000000)⟩, ⟨259, true, (66729/200000)⟩, ⟨125, true, (18459/50000)⟩, ⟨247, true, (34157/100000)⟩, ⟨245, true, (399321/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [73, 71, 22], ⟨156, true, (157443/500000)⟩⟩, ⟨.polynomial 74, [38, 30, 70], ⟨189, true, (31817/100000)⟩⟩, ⟨.polynomial 75, [13, 11, 97, 42, 65], ⟨16, true, (69373/500000)⟩⟩, ⟨.polynomial 3, [18, 96, 14, 37, 64], ⟨15, true, (2671/20000)⟩⟩, ⟨.polynomial 4, [102, 17, 100, 42, 56], ⟨29, true, (29407/250000)⟩⟩, ⟨.polynomial 5, [94, 92, 93, 10, 62], ⟨126, true, (117159/1000000)⟩⟩, ⟨.polynomial 6, [94, 10, 20, 93, 63], ⟨269, true, (69889/500000)⟩⟩, ⟨.polynomial 76, [95, 20, 46, 0, 62], ⟨268, true, (93013/1000000)⟩⟩]
def state13 : List Endpoint := [⟨268, true, (93013/1000000)⟩, ⟨269, true, (69889/500000)⟩, ⟨126, true, (117159/1000000)⟩, ⟨29, true, (29407/250000)⟩, ⟨15, true, (2671/20000)⟩, ⟨16, true, (69373/500000)⟩, ⟨189, true, (31817/100000)⟩, ⟨156, true, (157443/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [23, 89, 18, 92, 72], ⟨358, true, (161497/1000000)⟩⟩, ⟨.polynomial 8, [26, 88, 104, 92, 71], ⟨346, true, (117407/1000000)⟩⟩, ⟨.polynomial 9, [25, 89, 105, 90, 72], ⟨356, true, (178371/1000000)⟩⟩, ⟨.polynomial 12, [50, 87, 25, 88, 68], ⟨489, true, (55061/500000)⟩⟩, ⟨.polynomial 13, [95, 89, 93, 13, 61], ⟨148, true, (138959/1000000)⟩⟩, ⟨.polynomial 14, [28, 99, 107, 49, 80], ⟨357, true, (155551/1000000)⟩⟩, ⟨.polynomial 77, [29, 86, 10, 17, 61], ⟨59, true, (133239/1000000)⟩⟩, ⟨.polynomial 15, [26, 15, 108, 98, 50], ⟨14, true, (216563/1000000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (216563/1000000)⟩, ⟨59, true, (133239/1000000)⟩, ⟨357, true, (155551/1000000)⟩, ⟨148, true, (138959/1000000)⟩, ⟨489, true, (55061/500000)⟩, ⟨356, true, (178371/1000000)⟩, ⟨346, true, (117407/1000000)⟩, ⟨358, true, (161497/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [26, 93, 32, 97, 62], ⟨48, true, (17449/125000)⟩⟩, ⟨.polynomial 17, [107, 5, 30, 98, 62], ⟨248, true, (115457/1000000)⟩⟩, ⟨.polynomial 18, [13, 18, 111, 32, 77], ⟨129, true, (60897/500000)⟩⟩, ⟨.polynomial 19, [27, 88, 32, 97, 64], ⟨279, true, (37461/250000)⟩⟩, ⟨.polynomial 78, [34, 89, 0, 8, 70], ⟨479, true, (46861/500000)⟩⟩, ⟨.polynomial 79, [105, 113, 98, 116, 102, 30, 67], ⟨46, true, (114169/1000000)⟩⟩, ⟨.polynomial 80, [20, 117, 40, 101, 115, 55, 52], ⟨18, true, (209689/1000000)⟩⟩, ⟨.polynomial 81, [23, 114, 4, 13, 37, 102, 79], ⟨369, true, (63021/500000)⟩⟩]
def state15 : List Endpoint := [⟨369, true, (63021/500000)⟩, ⟨18, true, (209689/1000000)⟩, ⟨46, true, (114169/1000000)⟩, ⟨479, true, (46861/500000)⟩, ⟨279, true, (37461/250000)⟩, ⟨129, true, (60897/500000)⟩, ⟨248, true, (115457/1000000)⟩, ⟨48, true, (17449/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [6, 0, 12, 115, 38, 57, 74], ⟨346, true, (3939/31250)⟩⟩, ⟨.polynomial 27, [23, 116, 38, 104, 6, 58, 77], ⟨369, true, (33169/250000)⟩⟩, ⟨.polynomial 28, [38, 101, 112, 10, 120, 115, 70], ⟨27, true, (183733/1000000)⟩⟩, ⟨.polynomial 32, [42, 102, 23, 109, 38, 51, 74], ⟨47, true, (16571/100000)⟩⟩, ⟨.polynomial 83, [10, 98, 16, 114, 41, 52, 83], ⟨578, true, (3079/25000)⟩⟩, ⟨.polynomial 33, [20, 26, 45, 108, 39, 28, 92], ⟨168, true, (94121/500000)⟩⟩, ⟨.polynomial 84, [12, 59, 18, 53, 43, 105, 85], ⟨178, true, (56759/500000)⟩⟩, ⟨.polynomial 85, [46, 60, 27, 109, 42, 101, 78], ⟨79, true, (150717/1000000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (150717/1000000)⟩, ⟨178, true, (56759/500000)⟩, ⟨168, true, (94121/500000)⟩, ⟨578, true, (3079/25000)⟩, ⟨47, true, (16571/100000)⟩, ⟨27, true, (183733/1000000)⟩, ⟨369, true, (33169/250000)⟩, ⟨346, true, (3939/31250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨79, true, (150717/1000000)⟩, ⟨178, true, (56759/500000)⟩, ⟨168, true, (94121/500000)⟩, ⟨578, true, (3079/25000)⟩, ⟨47, true, (16571/100000)⟩, ⟨27, true, (183733/1000000)⟩, ⟨369, true, (33169/250000)⟩, ⟨346, true, (3939/31250)⟩, ⟨18, true, (209689/1000000)⟩, ⟨46, true, (114169/1000000)⟩, ⟨479, true, (46861/500000)⟩, ⟨279, true, (37461/250000)⟩, ⟨129, true, (60897/500000)⟩, ⟨248, true, (115457/1000000)⟩, ⟨48, true, (17449/125000)⟩, ⟨59, true, (133239/1000000)⟩, ⟨357, true, (155551/1000000)⟩, ⟨148, true, (138959/1000000)⟩, ⟨356, true, (178371/1000000)⟩, ⟨268, true, (93013/1000000)⟩, ⟨269, true, (69889/500000)⟩, ⟨126, true, (117159/1000000)⟩, ⟨15, true, (2671/20000)⟩, ⟨16, true, (69373/500000)⟩, ⟨145, true, (154607/500000)⟩, ⟨389, true, (186873/500000)⟩, ⟨247, true, (34157/100000)⟩, ⟨245, true, (399321/1000000)⟩, ⟨56, true, (4131/12500)⟩, ⟨38, true, (307379/1000000)⟩, ⟨289, true, (35171/50000)⟩, ⟨249, true, (35171/50000)⟩, ⟨35, true, (355491/500000)⟩, ⟨89, true, (425391/1000000)⟩, ⟨678, true, (20231/125000)⟩, ⟨147, false, (34547/125000)⟩, ⟨457, true, (61607/500000)⟩, ⟨167, false, (164779/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨179, false, (53338853457/250000000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 24, 25, 26, 28, 29, 33, 34, 38, 39, 41, 42, 45, 46, 47, 50, 51, 52, 56, 58, 61, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [5, 90, 82], ⟨25, true, (369733/1000000)⟩⟩, ⟨.polynomial 39, [92, 24, 76], ⟨13, true, (162373/500000)⟩⟩, ⟨.polynomial 42, [89, 85, 20], ⟨235, true, (364371/1000000)⟩⟩, ⟨.polynomial 43, [90, 24, 78], ⟨123, true, (303159/1000000)⟩⟩, ⟨.polynomial 44, [91, 24, 10], ⟨239, true, (182727/500000)⟩⟩, ⟨.polynomial 47, [87, 16, 72], ⟨259, true, (83961/250000)⟩⟩, ⟨.polynomial 48, [87, 25, 40], ⟨278, true, (347861/1000000)⟩⟩, ⟨.polynomial 86, [85, 81, 17], ⟨349, true, (434907/1000000)⟩⟩]
def state17 : List Endpoint := [⟨349, true, (434907/1000000)⟩, ⟨278, true, (347861/1000000)⟩, ⟨259, true, (83961/250000)⟩, ⟨239, true, (182727/500000)⟩, ⟨123, true, (303159/1000000)⟩, ⟨235, true, (364371/1000000)⟩, ⟨13, true, (162373/500000)⟩, ⟨25, true, (369733/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [24, 82, 75], ⟨359, true, (341551/1000000)⟩⟩, ⟨.polynomial 50, [84, 49, 46], ⟨137, false, (118211/250000)⟩⟩, ⟨.polynomial 51, [0, 84, 51], ⟨139, false, (1483/2500)⟩⟩, ⟨.polynomial 87, [82, 21, 49], ⟨149, true, (304791/1000000)⟩⟩, ⟨.polynomial 54, [13, 50, 78], ⟨189, true, (324587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 97, 22, 105, 42, 99, 90], ⟨368, true, (125709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [78, 96, 104, 19, 46, 11], ⟨357, true, (77961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [76, 33, 43, 106, 13, 37], ⟨16, true, (143209/1000000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (143209/1000000)⟩, ⟨357, true, (77961/500000)⟩, ⟨368, true, (125709/1000000)⟩, ⟨189, true, (324587/1000000)⟩, ⟨149, true, (304791/1000000)⟩, ⟨139, false, (1483/2500)⟩, ⟨137, false, (118211/250000)⟩, ⟨359, true, (341551/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [77, 34, 44, 107, 75, 7], ⟨369, false, (176401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [77, 92, 1, 108, 31, 94, 34], ⟨468, true, (5347/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [76, 54, 108, 22, 107, 6, 87], ⟨179, true, (24309/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [75, 94, 40, 106, 46, 99, 43], ⟨456, true, (110621/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [76, 95, 41, 107, 46, 98, 91], ⟨467, true, (15991/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [77, 96, 42, 108, 52, 13, 9], ⟨469, true, (24347/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [78, 97, 43, 109, 33, 96, 3], ⟨679, true, (52933/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [79, 98, 44, 110, 53, 48, 10], ⟨689, true, (390999/1000000)⟩⟩]
def state19 : List Endpoint := [⟨689, true, (390999/1000000)⟩, ⟨679, true, (52933/500000)⟩, ⟨469, true, (24347/62500)⟩, ⟨467, true, (15991/100000)⟩, ⟨456, true, (110621/500000)⟩, ⟨179, true, (24309/200000)⟩, ⟨468, true, (5347/50000)⟩, ⟨369, false, (176401/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [79, 4, 107, 108, 55, 18], ⟨269, true, (70037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [64, 4, 106, 109, 77, 60], ⟨167, false, (327947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [80, 4, 1, 110, 39, 56], ⟨268, true, (46673/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [81, 37, 38, 53, 113, 104, 52], ⟨378, true, (202711/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [77, 4, 3, 1, 55, 101, 100], ⟨456, true, (57507/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [78, 95, 40, 22, 56, 102, 101], ⟨457, true, (15699/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [77, 40, 104, 108, 26, 115, 42], ⟨127, true, (47483/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [75, 97, 105, 3, 26, 61], ⟨279, true, (151693/1000000)⟩⟩]
def state20 : List Endpoint := [⟨279, true, (151693/1000000)⟩, ⟨127, true, (47483/250000)⟩, ⟨457, true, (15699/125000)⟩, ⟨456, true, (57507/250000)⟩, ⟨378, true, (202711/1000000)⟩, ⟨268, true, (46673/500000)⟩, ⟨167, false, (327947/1000000)⟩, ⟨269, true, (70037/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 4,1, false⟩, [76, 98, 106, 4, 111, 49, 74], ⟨147, false, (137799/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [76, 103, 104, 3, 42, 61, 17], ⟨67, true, (157897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [77, 104, 105, 4, 41, 52, 109], ⟨367, true, (22653/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [77, 16, 45, 106, 49, 43, 68], ⟨78, true, (41103/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [78, 17, 46, 107, 18, 38, 12], ⟨678, true, (17463/100000)⟩⟩, ⟨.polynomial 88, [24, 81], ⟨139, true, (209587/1000000)⟩⟩, ⟨.polynomial 0, [3, 106], ⟨35, true, (142623/200000)⟩⟩, ⟨.polynomial 60, [120, 16], ⟨249, true, (176429/250000)⟩⟩]
def state21 : List Endpoint := [⟨249, true, (176429/250000)⟩, ⟨35, true, (142623/200000)⟩, ⟨139, true, (209587/1000000)⟩, ⟨678, true, (17463/100000)⟩, ⟨78, true, (41103/200000)⟩, ⟨367, true, (22653/200000)⟩, ⟨67, true, (157897/1000000)⟩, ⟨147, false, (137799/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨249, true, (176429/250000)⟩, ⟨35, true, (142623/200000)⟩, ⟨139, true, (209587/1000000)⟩, ⟨678, true, (17463/100000)⟩, ⟨78, true, (41103/200000)⟩, ⟨67, true, (157897/1000000)⟩, ⟨147, false, (137799/500000)⟩, ⟨279, true, (151693/1000000)⟩, ⟨127, true, (47483/250000)⟩, ⟨457, true, (15699/125000)⟩, ⟨456, true, (57507/250000)⟩, ⟨378, true, (202711/1000000)⟩, ⟨268, true, (46673/500000)⟩, ⟨167, false, (327947/1000000)⟩, ⟨269, true, (70037/500000)⟩, ⟨689, true, (390999/1000000)⟩, ⟨679, true, (52933/500000)⟩, ⟨467, true, (15991/100000)⟩, ⟨179, true, (24309/200000)⟩, ⟨369, false, (176401/500000)⟩, ⟨16, true, (143209/1000000)⟩, ⟨357, true, (77961/500000)⟩, ⟨368, true, (125709/1000000)⟩, ⟨139, false, (1483/2500)⟩, ⟨235, true, (364371/1000000)⟩, ⟨25, true, (369733/1000000)⟩, ⟨79, true, (150717/1000000)⟩, ⟨178, true, (56759/500000)⟩, ⟨578, true, (3079/25000)⟩, ⟨47, true, (16571/100000)⟩, ⟨369, true, (33169/250000)⟩, ⟨346, true, (3939/31250)⟩, ⟨479, true, (46861/500000)⟩, ⟨129, true, (60897/500000)⟩, ⟨248, true, (115457/1000000)⟩, ⟨59, true, (133239/1000000)⟩, ⟨15, true, (2671/20000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨179, false, (53338853457/250000000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 29, 37, 39, 40, 41, 43, 44, 46, 47, 50, 52, 53, 55, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 61, [79, 16], ⟨289, true, (176429/250000)⟩⟩, ⟨.polynomial 89, [91, 87, 13], ⟨28, true, (139673/500000)⟩⟩, ⟨.polynomial 63, [91, 22, 75], ⟨13, true, (329209/1000000)⟩⟩, ⟨.polynomial 64, [92, 89, 25], ⟨38, true, (311709/1000000)⟩⟩, ⟨.polynomial 90, [33, 92, 13], ⟨45, true, (192151/500000)⟩⟩, ⟨.polynomial 65, [93, 10, 71], ⟨56, true, (343897/1000000)⟩⟩, ⟨.polynomial 91, [94, 10, 34], ⟨58, true, (16867/40000)⟩⟩, ⟨.polynomial 92, [11, 33, 71], ⟨89, true, (28077/62500)⟩⟩]
def state22 : List Endpoint := [⟨89, true, (28077/62500)⟩, ⟨58, true, (16867/40000)⟩, ⟨56, true, (343897/1000000)⟩, ⟨45, true, (192151/500000)⟩, ⟨38, true, (311709/1000000)⟩, ⟨13, true, (329209/1000000)⟩, ⟨28, true, (139673/500000)⟩, ⟨289, true, (176429/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [93, 22, 38], ⟨239, true, (1463/4000)⟩⟩, ⟨.polynomial 1, [91, 90, 19], ⟨245, true, (104007/250000)⟩⟩, ⟨.polynomial 67, [92, 89, 27], ⟨247, true, (34591/100000)⟩⟩, ⟨.polynomial 68, [91, 19, 79], ⟨125, true, (93983/250000)⟩⟩, ⟨.polynomial 69, [92, 19, 77], ⟨259, true, (337693/1000000)⟩⟩, ⟨.polynomial 93, [92, 25, 16], ⟨278, true, (22561/62500)⟩⟩, ⟨.polynomial 70, [35, 86, 79], ⟨359, true, (170961/500000)⟩⟩, ⟨.polynomial 2, [26, 87, 79], ⟨389, true, (388711/1000000)⟩⟩]
def state23 : List Endpoint := [⟨389, true, (388711/1000000)⟩, ⟨359, true, (170961/500000)⟩, ⟨278, true, (22561/62500)⟩, ⟨259, true, (337693/1000000)⟩, ⟨125, true, (93983/250000)⟩, ⟨247, true, (34591/100000)⟩, ⟨245, true, (104007/250000)⟩, ⟨239, true, (1463/4000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 71, [25, 85, 84], ⟨145, true, (38949/125000)⟩⟩, ⟨.polynomial 72, [86, 49, 35], ⟨149, true, (308267/1000000)⟩⟩, ⟨.polynomial 74, [45, 36, 82], ⟨189, true, (328063/1000000)⟩⟩, ⟨.polynomial 75, [16, 13, 108, 55, 78], ⟨16, true, (30051/200000)⟩⟩, ⟨.polynomial 3, [21, 107, 17, 55, 77], ⟨15, true, (139149/1000000)⟩⟩, ⟨.polynomial 4, [112, 20, 19, 54, 70], ⟨29, true, (60213/500000)⟩⟩, ⟨.polynomial 5, [105, 103, 104, 10, 75], ⟨126, true, (118069/1000000)⟩⟩, ⟨.polynomial 6, [105, 10, 23, 104, 76], ⟨269, true, (140633/1000000)⟩⟩]
def state24 : List Endpoint := [⟨269, true, (140633/1000000)⟩, ⟨126, true, (118069/1000000)⟩, ⟨29, true, (60213/500000)⟩, ⟨15, true, (139149/1000000)⟩, ⟨16, true, (30051/200000)⟩, ⟨189, true, (328063/1000000)⟩, ⟨149, true, (308267/1000000)⟩, ⟨145, true, (38949/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [106, 23, 58, 0, 76], ⟨268, true, (2927/31250)⟩⟩, ⟨.polynomial 9, [26, 98, 114, 99, 83], ⟨356, true, (44673/250000)⟩⟩, ⟨.polynomial 12, [60, 96, 26, 97, 79], ⟨489, true, (110679/1000000)⟩⟩, ⟨.polynomial 13, [104, 98, 102, 10, 73], ⟨148, true, (139391/1000000)⟩⟩, ⟨.polynomial 14, [29, 108, 116, 52, 90], ⟨357, true, (156231/1000000)⟩⟩, ⟨.polynomial 77, [30, 96, 8, 14, 73], ⟨59, true, (136219/1000000)⟩⟩, ⟨.polynomial 15, [27, 12, 117, 107, 53], ⟨14, true, (7583/31250)⟩⟩, ⟨.polynomial 94, [119, 17, 35, 111, 92], ⟨578, true, (127017/1000000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (127017/1000000)⟩, ⟨14, true, (7583/31250)⟩, ⟨59, true, (136219/1000000)⟩, ⟨357, true, (156231/1000000)⟩, ⟨148, true, (139391/1000000)⟩, ⟨489, true, (110679/1000000)⟩, ⟨356, true, (44673/250000)⟩, ⟨268, true, (2927/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 16, [28, 103, 25, 107, 75], ⟨48, true, (142557/1000000)⟩⟩, ⟨.polynomial 17, [117, 6, 32, 108, 75], ⟨248, true, (115861/1000000)⟩⟩, ⟨.polynomial 18, [12, 16, 121, 34, 89], ⟨129, true, (123683/1000000)⟩⟩, ⟨.polynomial 19, [26, 99, 34, 107, 77], ⟨279, true, (152061/1000000)⟩⟩, ⟨.polynomial 78, [36, 100, 0, 9, 83], ⟨479, true, (94343/1000000)⟩⟩, ⟨.polynomial 20, [114, 31, 110, 32, 68, 16, 96], ⟨146, true, (251499/1000000)⟩⟩, ⟨.polynomial 95, [19, 128, 37, 18, 3, 124, 87], ⟨69, true, (178909/1000000)⟩⟩, ⟨.polynomial 79, [117, 125, 110, 128, 114, 33, 82], ⟨46, true, (116777/1000000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (116777/1000000)⟩, ⟨69, true, (178909/1000000)⟩, ⟨146, true, (251499/1000000)⟩, ⟨479, true, (94343/1000000)⟩, ⟨279, true, (152061/1000000)⟩, ⟨129, true, (123683/1000000)⟩, ⟨248, true, (115861/1000000)⟩, ⟨48, true, (142557/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨46, true, (116777/1000000)⟩, ⟨69, true, (178909/1000000)⟩, ⟨146, true, (251499/1000000)⟩, ⟨479, true, (94343/1000000)⟩, ⟨279, true, (152061/1000000)⟩, ⟨129, true, (123683/1000000)⟩, ⟨248, true, (115861/1000000)⟩, ⟨48, true, (142557/1000000)⟩, ⟨578, true, (127017/1000000)⟩, ⟨14, true, (7583/31250)⟩, ⟨59, true, (136219/1000000)⟩, ⟨357, true, (156231/1000000)⟩, ⟨148, true, (139391/1000000)⟩, ⟨489, true, (110679/1000000)⟩, ⟨356, true, (44673/250000)⟩, ⟨268, true, (2927/31250)⟩, ⟨269, true, (140633/1000000)⟩, ⟨126, true, (118069/1000000)⟩, ⟨15, true, (139149/1000000)⟩, ⟨16, true, (30051/200000)⟩, ⟨189, true, (328063/1000000)⟩, ⟨389, true, (388711/1000000)⟩, ⟨247, true, (34591/100000)⟩, ⟨245, true, (104007/250000)⟩, ⟨89, true, (28077/62500)⟩, ⟨56, true, (343897/1000000)⟩, ⟨38, true, (311709/1000000)⟩, ⟨13, true, (329209/1000000)⟩, ⟨289, true, (176429/250000)⟩, ⟨249, true, (176429/250000)⟩, ⟨35, true, (142623/200000)⟩, ⟨139, true, (209587/1000000)⟩, ⟨678, true, (17463/100000)⟩, ⟨78, true, (41103/200000)⟩, ⟨147, false, (137799/500000)⟩, ⟨127, true, (47483/250000)⟩, ⟨457, true, (15699/125000)⟩, ⟨456, true, (57507/250000)⟩, ⟨167, false, (327947/1000000)⟩, ⟨689, true, (390999/1000000)⟩, ⟨179, true, (24309/200000)⟩, ⟨369, false, (176401/500000)⟩, ⟨368, true, (125709/1000000)⟩, ⟨25, true, (369733/1000000)⟩, ⟨369, true, (33169/250000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨179, false, (53338853457/250000000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 29, 30, 32, 34, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 53, 55, 58, 59, 62, 65, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [20, 97, 24, 81, 95, 42, 41], ⟨18, true, (47607/200000)⟩⟩, ⟨.polynomial 82, [7, 45, 14, 94, 30, 43, 56], ⟨346, true, (6543/50000)⟩⟩, ⟨.polynomial 27, [22, 95, 30, 83, 7, 44, 59], ⟨369, true, (13497/100000)⟩⟩, ⟨.polynomial 28, [46, 80, 91, 12, 99, 94, 52], ⟨27, true, (1523/8000)⟩⟩, ⟨.polynomial 32, [34, 81, 22, 88, 31, 40, 56], ⟨47, true, (42517/250000)⟩⟩, ⟨.polynomial 84, [11, 45, 18, 40, 33, 82, 65], ⟨178, true, (115249/1000000)⟩⟩, ⟨.polynomial 96, [33, 45, 37, 100, 101, 48, 71], ⟨168, true, (10097/50000)⟩⟩, ⟨.polynomial 85, [37, 47, 25, 87, 34, 80, 59], ⟨79, true, (31151/200000)⟩⟩]
def state27 : List Endpoint := [⟨79, true, (31151/200000)⟩, ⟨168, true, (10097/50000)⟩, ⟨178, true, (115249/1000000)⟩, ⟨47, true, (42517/250000)⟩, ⟨27, true, (1523/8000)⟩, ⟨369, true, (13497/100000)⟩, ⟨346, true, (6543/50000)⟩, ⟨18, true, (47607/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [4, 104, 96], ⟨25, true, (3011/8000)⟩⟩, ⟨.polynomial 97, [106, 9, 7], ⟨34, true, (340637/1000000)⟩⟩, ⟨.polynomial 39, [107, 29, 91], ⟨13, true, (67251/200000)⟩⟩, ⟨.polynomial 98, [108, 12, 8], ⟨39, true, (406879/1000000)⟩⟩, ⟨.polynomial 99, [45, 4, 84], ⟨89, true, (45427/100000)⟩⟩, ⟨.polynomial 43, [106, 30, 94], ⟨123, true, (304069/1000000)⟩⟩, ⟨.polynomial 44, [107, 30, 11], ⟨239, true, (368603/1000000)⟩⟩, ⟨.polynomial 47, [103, 19, 88], ⟨259, true, (338061/1000000)⟩⟩]
def state28 : List Endpoint := [⟨259, true, (338061/1000000)⟩, ⟨239, true, (368603/1000000)⟩, ⟨123, true, (304069/1000000)⟩, ⟨89, true, (45427/100000)⟩, ⟨39, true, (406879/1000000)⟩, ⟨13, true, (67251/200000)⟩, ⟨34, true, (340637/1000000)⟩, ⟨25, true, (3011/8000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 48, [103, 31, 48], ⟨278, true, (180647/500000)⟩⟩, ⟨.polynomial 86, [101, 97, 20], ⟨349, true, (54441/125000)⟩⟩, ⟨.polynomial 49, [29, 98, 91], ⟨359, true, (342231/1000000)⟩⟩, ⟨.polynomial 50, [100, 65, 57], ⟨137, false, (471233/1000000)⟩⟩, ⟨.polynomial 51, [0, 100, 67], ⟨139, false, (591589/1000000)⟩⟩, ⟨.polynomial 87, [98, 24, 61], ⟨149, true, (38611/125000)⟩⟩, ⟨.polynomial 54, [16, 62, 94], ⟨189, true, (164897/500000)⟩⟩, ⟨.polynomial 100, [19, 79], ⟨29, true, (124387/1000000)⟩⟩]
def state29 : List Endpoint := [⟨29, true, (124387/1000000)⟩, ⟨189, true, (164897/500000)⟩, ⟨149, true, (38611/125000)⟩, ⟨139, false, (591589/1000000)⟩, ⟨137, false, (471233/1000000)⟩, ⟨359, true, (342231/1000000)⟩, ⟨349, true, (54441/125000)⟩, ⟨278, true, (180647/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 101, [5, 74], ⟨589, true, (1922/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [96, 115, 25, 123, 51, 117, 108], ⟨368, true, (12637/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [96, 114, 122, 22, 33, 32, 105], ⟨478, true, (207/2000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 42, 121, 125, 22, 49, 0], ⟨467, true, (80559/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [95, 42, 53, 125, 17, 46], ⟨16, true, (9611/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [96, 43, 54, 126, 17, 39], ⟨69, true, (182497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [97, 44, 55, 127, 95, 11], ⟨369, false, (17001/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [97, 112, 2, 128, 38, 114, 43], ⟨468, true, (107451/1000000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (107451/1000000)⟩, ⟨369, false, (17001/50000)⟩, ⟨69, true, (182497/1000000)⟩, ⟨16, true, (9611/62500)⟩, ⟨467, true, (80559/500000)⟩, ⟨478, true, (207/2000)⟩, ⟨368, true, (12637/100000)⟩, ⟨589, true, (1922/15625)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [98, 113, 3, 129, 24, 112, 72], ⟨679, true, (106751/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 69, 129, 28, 128, 11, 108], ⟨179, true, (122097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [96, 115, 51, 127, 63, 16, 12], ⟨469, true, (78581/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [97, 116, 52, 128, 63, 56, 12], ⟨689, true, (198853/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [97, 73, 125, 126, 65, 20], ⟨269, true, (70341/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [98, 74, 126, 127, 92, 50, 12], ⟨689, false, (151737/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [83, 10, 125, 128, 96, 72], ⟨167, false, (327821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [99, 4, 2, 129, 45, 67], ⟨268, true, (11717/125000)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (11717/125000)⟩, ⟨167, false, (327821/1000000)⟩, ⟨689, false, (151737/250000)⟩, ⟨269, true, (70341/500000)⟩, ⟨689, true, (198853/500000)⟩, ⟨469, true, (78581/200000)⟩, ⟨179, true, (122097/1000000)⟩, ⟨679, true, (106751/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨268, true, (11717/125000)⟩, ⟨167, false, (327821/1000000)⟩, ⟨689, false, (151737/250000)⟩, ⟨269, true, (70341/500000)⟩, ⟨689, true, (198853/500000)⟩, ⟨179, true, (122097/1000000)⟩, ⟨679, true, (106751/1000000)⟩, ⟨468, true, (107451/1000000)⟩, ⟨369, false, (17001/50000)⟩, ⟨69, true, (182497/1000000)⟩, ⟨16, true, (9611/62500)⟩, ⟨467, true, (80559/500000)⟩, ⟨368, true, (12637/100000)⟩, ⟨29, true, (124387/1000000)⟩, ⟨189, true, (164897/500000)⟩, ⟨139, false, (591589/1000000)⟩, ⟨137, false, (471233/1000000)⟩, ⟨278, true, (180647/500000)⟩, ⟨239, true, (368603/1000000)⟩, ⟨123, true, (304069/1000000)⟩, ⟨89, true, (45427/100000)⟩, ⟨13, true, (67251/200000)⟩, ⟨34, true, (340637/1000000)⟩, ⟨25, true, (3011/8000)⟩, ⟨79, true, (31151/200000)⟩, ⟨168, true, (10097/50000)⟩, ⟨178, true, (115249/1000000)⟩, ⟨47, true, (42517/250000)⟩, ⟨369, true, (13497/100000)⟩, ⟨346, true, (6543/50000)⟩, ⟨18, true, (47607/200000)⟩, ⟨46, true, (116777/1000000)⟩, ⟨146, true, (251499/1000000)⟩, ⟨479, true, (94343/1000000)⟩, ⟨279, true, (152061/1000000)⟩, ⟨129, true, (123683/1000000)⟩, ⟨248, true, (115861/1000000)⟩, ⟨48, true, (142557/1000000)⟩, ⟨578, true, (127017/1000000)⟩, ⟨59, true, (136219/1000000)⟩, ⟨148, true, (139391/1000000)⟩, ⟨356, true, (44673/250000)⟩, ⟨15, true, (139149/1000000)⟩, ⟨389, true, (388711/1000000)⟩, ⟨247, true, (34591/100000)⟩, ⟨245, true, (104007/250000)⟩, ⟨56, true, (343897/1000000)⟩, ⟨289, true, (176429/250000)⟩, ⟨35, true, (142623/200000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 50, 52, 54, 58, 61, 62, 63, 65, 68, 70, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 33, 34, 44, 95, 86, 43], ⟨378, true, (210027/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [59, 5, 4, 1, 46, 83, 82], ⟨456, true, (11999/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [60, 77, 36, 19, 47, 84, 83], ⟨457, true, (12737/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [59, 36, 86, 90, 22, 97, 38], ⟨127, true, (191619/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [57, 79, 87, 3, 22, 51], ⟨279, true, (76233/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 84, 85, 2, 27, 53, 26], ⟨37, true, (401497/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 85, 86, 3, 37, 52, 16], ⟨67, true, (32863/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [59, 86, 87, 4, 36, 48, 91], ⟨367, true, (114143/1000000)⟩⟩]
def state32 : List Endpoint := [⟨367, true, (114143/1000000)⟩, ⟨67, true, (32863/200000)⟩, ⟨37, true, (401497/1000000)⟩, ⟨279, true, (76233/500000)⟩, ⟨127, true, (191619/1000000)⟩, ⟨457, true, (12737/100000)⟩, ⟨456, true, (11999/50000)⟩, ⟨378, true, (210027/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [59, 13, 41, 88, 45, 38, 28], ⟨78, true, (109061/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [60, 14, 42, 89, 16, 34, 13], ⟨678, true, (89431/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,1, false⟩, [12, 85, 16, 0, 42, 50, 61], ⟨147, false, (274297/1000000)⟩⟩, ⟨.polynomial 88, [25, 64], ⟨139, true, (212949/1000000)⟩⟩, ⟨.polynomial 0, [4, 89], ⟨35, true, (713993/1000000)⟩⟩, ⟨.polynomial 60, [103, 19], ⟨249, true, (706601/1000000)⟩⟩, ⟨.polynomial 61, [104, 20], ⟨289, true, (706601/1000000)⟩⟩, ⟨.polynomial 63, [115, 25, 99], ⟨13, true, (5309/15625)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (5309/15625)⟩, ⟨289, true, (706601/1000000)⟩, ⟨249, true, (706601/1000000)⟩, ⟨35, true, (713993/1000000)⟩, ⟨139, true, (212949/1000000)⟩, ⟨147, false, (274297/1000000)⟩, ⟨678, true, (89431/500000)⟩, ⟨78, true, (109061/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 64, [116, 113, 28], ⟨38, true, (31237/100000)⟩⟩, ⟨.polynomial 102, [117, 26, 45], ⟨39, true, (410467/1000000)⟩⟩, ⟨.polynomial 90, [45, 117, 15], ⟨45, true, (195219/500000)⟩⟩, ⟨.polynomial 65, [118, 12, 96], ⟨56, true, (70063/200000)⟩⟩, ⟨.polynomial 91, [119, 11, 58], ⟨58, true, (438139/1000000)⟩⟩, ⟨.polynomial 92, [12, 45, 96], ⟨89, true, (466877/1000000)⟩⟩, ⟨.polynomial 103, [118, 112, 14], ⟨237, true, (300143/1000000)⟩⟩, ⟨.polynomial 66, [119, 26, 51], ⟨239, true, (92163/250000)⟩⟩]
def state34 : List Endpoint := [⟨239, true, (92163/250000)⟩, ⟨237, true, (300143/1000000)⟩, ⟨89, true, (466877/1000000)⟩, ⟨58, true, (438139/1000000)⟩, ⟨56, true, (70063/200000)⟩, ⟨45, true, (195219/500000)⟩, ⟨39, true, (410467/1000000)⟩, ⟨38, true, (31237/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨239, true, (92163/250000)⟩, ⟨237, true, (300143/1000000)⟩, ⟨89, true, (466877/1000000)⟩, ⟨58, true, (438139/1000000)⟩, ⟨56, true, (70063/200000)⟩, ⟨45, true, (195219/500000)⟩, ⟨39, true, (410467/1000000)⟩, ⟨38, true, (31237/100000)⟩, ⟨13, true, (5309/15625)⟩, ⟨289, true, (706601/1000000)⟩, ⟨249, true, (706601/1000000)⟩, ⟨35, true, (713993/1000000)⟩, ⟨139, true, (212949/1000000)⟩, ⟨147, false, (274297/1000000)⟩, ⟨678, true, (89431/500000)⟩, ⟨78, true, (109061/500000)⟩, ⟨67, true, (32863/200000)⟩, ⟨37, true, (401497/1000000)⟩, ⟨279, true, (76233/500000)⟩, ⟨127, true, (191619/1000000)⟩, ⟨457, true, (12737/100000)⟩, ⟨456, true, (11999/50000)⟩, ⟨378, true, (210027/1000000)⟩, ⟨268, true, (11717/125000)⟩, ⟨167, false, (327821/1000000)⟩, ⟨689, true, (198853/500000)⟩, ⟨179, true, (122097/1000000)⟩, ⟨369, false, (17001/50000)⟩, ⟨467, true, (80559/500000)⟩, ⟨368, true, (12637/100000)⟩, ⟨29, true, (124387/1000000)⟩, ⟨139, false, (591589/1000000)⟩, ⟨137, false, (471233/1000000)⟩, ⟨25, true, (3011/8000)⟩, ⟨178, true, (115249/1000000)⟩, ⟨369, true, (13497/100000)⟩, ⟨346, true, (6543/50000)⟩, ⟨479, true, (94343/1000000)⟩, ⟨248, true, (115861/1000000)⟩, ⟨59, true, (136219/1000000)⟩, ⟨15, true, (139149/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 35, 36, 37, 39, 40, 47, 50, 52, 53, 57, 60, 63, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 1, [85, 84, 21], ⟨245, true, (21299/50000)⟩⟩, ⟨.polynomial 67, [86, 83, 29], ⟨247, true, (173559/500000)⟩⟩, ⟨.polynomial 68, [85, 21, 73], ⟨125, true, (377619/1000000)⟩⟩, ⟨.polynomial 69, [86, 21, 71], ⟨259, true, (169233/500000)⟩⟩, ⟨.polynomial 93, [86, 27, 18], ⟨278, true, (182799/500000)⟩⟩, ⟨.polynomial 2, [27, 80, 72], ⟨389, true, (396027/1000000)⟩⟩, ⟨.polynomial 71, [26, 78, 77], ⟨145, true, (31337/100000)⟩⟩, ⟨.polynomial 72, [79, 44, 33], ⟨149, true, (967/3125)⟩⟩]
def state35 : List Endpoint := [⟨149, true, (967/3125)⟩, ⟨145, true, (31337/100000)⟩, ⟨389, true, (396027/1000000)⟩, ⟨278, true, (182799/500000)⟩, ⟨259, true, (169233/500000)⟩, ⟨125, true, (377619/1000000)⟩, ⟨247, true, (173559/500000)⟩, ⟨245, true, (21299/50000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 74, [42, 34, 75], ⟨189, true, (165173/500000)⟩⟩, ⟨.polynomial 75, [17, 13, 101, 49, 71], ⟨16, true, (19729/125000)⟩⟩, ⟨.polynomial 3, [21, 100, 18, 49, 70], ⟨15, true, (142309/1000000)⟩⟩, ⟨.polynomial 104, [103, 50, 17, 15, 73], ⟨69, true, (46781/250000)⟩⟩, ⟨.polynomial 5, [98, 96, 97, 9, 68], ⟨126, true, (14787/125000)⟩⟩, ⟨.polynomial 6, [98, 9, 23, 97, 69], ⟨269, true, (17607/125000)⟩⟩, ⟨.polynomial 76, [99, 23, 52, 0, 69], ⟨268, true, (93853/1000000)⟩⟩, ⟨.polynomial 9, [26, 91, 107, 92, 76], ⟨356, true, (22353/125000)⟩⟩]
def state36 : List Endpoint := [⟨356, true, (22353/125000)⟩, ⟨268, true, (93853/1000000)⟩, ⟨269, true, (17607/125000)⟩, ⟨126, true, (14787/125000)⟩, ⟨69, true, (46781/250000)⟩, ⟨15, true, (142309/1000000)⟩, ⟨16, true, (19729/125000)⟩, ⟨189, true, (165173/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 12, [54, 89, 26, 90, 72], ⟨489, true, (110853/1000000)⟩⟩, ⟨.polynomial 13, [97, 91, 95, 10, 66], ⟨148, true, (139713/1000000)⟩⟩, ⟨.polynomial 15, [26, 10, 108, 98, 49], ⟨14, true, (249497/1000000)⟩⟩, ⟨.polynomial 105, [36, 102, 110, 20, 83], ⟨357, true, (3933/25000)⟩⟩, ⟨.polynomial 94, [111, 15, 35, 103, 84], ⟨578, true, (409/3125)⟩⟩, ⟨.polynomial 16, [28, 95, 24, 99, 67], ⟨48, true, (72943/500000)⟩⟩, ⟨.polynomial 17, [109, 5, 31, 100, 67], ⟨248, true, (29003/250000)⟩⟩, ⟨.polynomial 18, [53, 15, 113, 33, 81], ⟨129, true, (31357/250000)⟩⟩]
def state37 : List Endpoint := [⟨129, true, (31357/250000)⟩, ⟨248, true, (29003/250000)⟩, ⟨48, true, (72943/500000)⟩, ⟨578, true, (409/3125)⟩, ⟨357, true, (3933/25000)⟩, ⟨14, true, (249497/1000000)⟩, ⟨148, true, (139713/1000000)⟩, ⟨489, true, (110853/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 19, [24, 91, 33, 99, 69], ⟨279, true, (76299/500000)⟩⟩, ⟨.polynomial 78, [35, 92, 0, 8, 75], ⟨479, true, (18907/200000)⟩⟩, ⟨.polynomial 20, [106, 30, 102, 31, 62, 15, 88], ⟨146, true, (128491/500000)⟩⟩, ⟨.polynomial 79, [108, 116, 101, 119, 105, 31, 73], ⟨46, true, (4721/40000)⟩⟩, ⟨.polynomial 80, [19, 120, 30, 104, 118, 57, 55], ⟨18, true, (126307/500000)⟩⟩, ⟨.polynomial 82, [6, 64, 12, 117, 39, 58, 79], ⟨346, true, (131867/1000000)⟩⟩, ⟨.polynomial 27, [21, 118, 39, 106, 6, 59, 82], ⟨369, true, (135691/1000000)⟩⟩, ⟨.polynomial 106, [20, 106, 101, 48, 121, 11, 63], ⟨59, true, (13837/100000)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (13837/100000)⟩, ⟨369, true, (135691/1000000)⟩, ⟨346, true, (131867/1000000)⟩, ⟨18, true, (126307/500000)⟩, ⟨46, true, (4721/40000)⟩, ⟨146, true, (128491/500000)⟩, ⟨479, true, (18907/200000)⟩, ⟨279, true, (76299/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 28, [65, 104, 115, 13, 123, 118, 76], ⟨27, true, (96341/500000)⟩⟩, ⟨.polynomial 32, [44, 105, 22, 112, 41, 53, 80], ⟨47, true, (86707/500000)⟩⟩, ⟨.polynomial 84, [11, 60, 17, 53, 43, 106, 89], ⟨178, true, (11569/100000)⟩⟩, ⟨.polynomial 96, [43, 60, 47, 124, 125, 64, 95], ⟨168, true, (52627/250000)⟩⟩, ⟨.polynomial 85, [47, 62, 25, 111, 44, 104, 83], ⟨79, true, (157881/1000000)⟩⟩, ⟨.polynomial 97, [129, 9, 7], ⟨34, true, (85723/250000)⟩⟩, ⟨.polynomial 39, [130, 28, 114], ⟨13, true, (42979/125000)⟩⟩, ⟨.polynomial 98, [131, 27, 8], ⟨39, true, (83163/200000)⟩⟩]
def state39 : List Endpoint := [⟨39, true, (83163/200000)⟩, ⟨13, true, (42979/125000)⟩, ⟨34, true, (85723/250000)⟩, ⟨79, true, (157881/1000000)⟩, ⟨168, true, (52627/250000)⟩, ⟨178, true, (11569/100000)⟩, ⟨47, true, (86707/500000)⟩, ⟨27, true, (96341/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨39, true, (83163/200000)⟩, ⟨13, true, (42979/125000)⟩, ⟨34, true, (85723/250000)⟩, ⟨79, true, (157881/1000000)⟩, ⟨168, true, (52627/250000)⟩, ⟨178, true, (11569/100000)⟩, ⟨47, true, (86707/500000)⟩, ⟨27, true, (96341/500000)⟩, ⟨59, true, (13837/100000)⟩, ⟨369, true, (135691/1000000)⟩, ⟨346, true, (131867/1000000)⟩, ⟨18, true, (126307/500000)⟩, ⟨46, true, (4721/40000)⟩, ⟨146, true, (128491/500000)⟩, ⟨479, true, (18907/200000)⟩, ⟨279, true, (76299/500000)⟩, ⟨129, true, (31357/250000)⟩, ⟨248, true, (29003/250000)⟩, ⟨48, true, (72943/500000)⟩, ⟨578, true, (409/3125)⟩, ⟨357, true, (3933/25000)⟩, ⟨148, true, (139713/1000000)⟩, ⟨489, true, (110853/1000000)⟩, ⟨356, true, (22353/125000)⟩, ⟨268, true, (93853/1000000)⟩, ⟨269, true, (17607/125000)⟩, ⟨126, true, (14787/125000)⟩, ⟨15, true, (142309/1000000)⟩, ⟨389, true, (396027/1000000)⟩, ⟨247, true, (173559/500000)⟩, ⟨245, true, (21299/50000)⟩, ⟨56, true, (70063/200000)⟩, ⟨38, true, (31237/100000)⟩, ⟨289, true, (706601/1000000)⟩, ⟨249, true, (706601/1000000)⟩, ⟨35, true, (713993/1000000)⟩, ⟨147, false, (274297/1000000)⟩, ⟨678, true, (89431/500000)⟩, ⟨78, true, (109061/500000)⟩, ⟨67, true, (32863/200000)⟩, ⟨457, true, (12737/100000)⟩, ⟨456, true, (11999/50000)⟩, ⟨167, false, (327821/1000000)⟩, ⟨179, true, (122097/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨349, false, (95718061819/125000000000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 34, 38, 39, 44, 47, 49, 50, 51, 53, 54, 55, 56, 60, 61, 64, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 99, [38, 3, 70], ⟨89, true, (469003/1000000)⟩⟩, ⟨.polynomial 43, [92, 27, 80], ⟨123, true, (38037/125000)⟩⟩, ⟨.polynomial 44, [93, 27, 11], ⟨239, true, (369547/1000000)⟩⟩, ⟨.polynomial 47, [89, 18, 74], ⟨259, true, (169299/500000)⟩⟩, ⟨.polynomial 48, [89, 28, 41], ⟨278, true, (73143/200000)⟩⟩, ⟨.polynomial 86, [87, 83, 19], ⟨349, true, (10893/25000)⟩⟩, ⟨.polynomial 49, [26, 84, 77], ⟨359, true, (8583/25000)⟩⟩, ⟨.polynomial 50, [86, 52, 49], ⟨137, false, (471107/1000000)⟩⟩]
def state40 : List Endpoint := [⟨137, false, (471107/1000000)⟩, ⟨359, true, (8583/25000)⟩, ⟨349, true, (10893/25000)⟩, ⟨278, true, (73143/200000)⟩, ⟨259, true, (169299/500000)⟩, ⟨239, true, (369547/1000000)⟩, ⟨123, true, (38037/125000)⟩, ⟨89, true, (469003/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 87, [83, 22, 51], ⟨149, true, (4838/15625)⟩⟩, ⟨.polynomial 54, [14, 52, 79], ⟨189, true, (330787/1000000)⟩⟩, ⟨.polynomial 100, [17, 64], ⟨29, true, (25179/200000)⟩⟩, ⟨.polynomial 101, [4, 59], ⟨589, true, (123399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 100, 24, 108, 44, 102, 93], ⟨368, true, (126471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [81, 99, 107, 20, 31, 30, 90], ⟨478, true, (26001/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 38, 106, 110, 20, 43, 0], ⟨467, true, (20289/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [80, 38, 46, 110, 16, 42], ⟨16, true, (159883/1000000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (159883/1000000)⟩, ⟨467, true, (20289/125000)⟩, ⟨478, true, (26001/250000)⟩, ⟨368, true, (126471/1000000)⟩, ⟨589, true, (123399/1000000)⟩, ⟨29, true, (25179/200000)⟩, ⟨189, true, (330787/1000000)⟩, ⟨149, true, (4838/15625)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [81, 39, 47, 111, 16, 24], ⟨69, true, (189603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [82, 40, 48, 112, 80, 10], ⟨369, false, (333821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [82, 97, 2, 113, 83, 45], ⟨56, false, (281411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [83, 98, 3, 114, 37, 100, 40], ⟨468, true, (108001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [84, 99, 4, 115, 23, 98, 63], ⟨679, true, (21431/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [83, 61, 115, 27, 114, 12, 94], ⟨179, true, (61099/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [3, 94, 61, 116, 84, 34], ⟨47, false, (442469/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [83, 102, 49, 114, 57, 17, 14], ⟨469, true, (393611/1000000)⟩⟩]
def state42 : List Endpoint := [⟨469, true, (393611/1000000)⟩, ⟨47, false, (442469/1000000)⟩, ⟨179, true, (61099/500000)⟩, ⟨679, true, (21431/200000)⟩, ⟨468, true, (108001/1000000)⟩, ⟨56, false, (281411/500000)⟩, ⟨369, false, (333821/1000000)⟩, ⟨69, true, (189603/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [84, 103, 50, 115, 57, 52, 14], ⟨689, true, (99979/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [84, 66, 112, 113, 59, 21], ⟨269, true, (70437/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [85, 67, 113, 114, 79, 48, 14], ⟨689, false, (75859/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [71, 12, 112, 115, 83, 63], ⟨167, false, (81903/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [86, 4, 2, 116, 45, 61], ⟨268, true, (2347/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 43, 44, 58, 119, 110, 57], ⟨378, true, (213341/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 5, 4, 1, 60, 107, 106], ⟨456, true, (4907/20000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [84, 101, 46, 26, 61, 108, 107], ⟨457, true, (128429/1000000)⟩⟩]
def state43 : List Endpoint := [⟨457, true, (128429/1000000)⟩, ⟨456, true, (4907/20000)⟩, ⟨378, true, (213341/1000000)⟩, ⟨268, true, (2347/25000)⟩, ⟨167, false, (81903/250000)⟩, ⟨689, false, (75859/125000)⟩, ⟨269, true, (70437/500000)⟩, ⟨689, true, (99979/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [83, 46, 110, 114, 30, 121, 48], ⟨127, true, (193009/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [81, 103, 111, 3, 30, 66], ⟨279, true, (6109/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [81, 108, 109, 2, 36, 69, 35], ⟨37, true, (406621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [82, 109, 110, 3, 47, 66, 19], ⟨67, true, (167669/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [83, 110, 111, 4, 46, 59, 115], ⟨367, true, (57169/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [83, 15, 51, 112, 55, 48, 36], ⟨78, true, (225711/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [84, 16, 52, 113, 18, 42, 13], ⟨678, true, (90631/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,1, false⟩, [12, 109, 18, 0, 52, 60, 85], ⟨147, false, (17059/62500)⟩⟩]
def state44 : List Endpoint := [⟨147, false, (17059/62500)⟩, ⟨678, true, (90631/500000)⟩, ⟨78, true, (225711/1000000)⟩, ⟨367, true, (57169/500000)⟩, ⟨67, true, (167669/1000000)⟩, ⟨37, true, (406621/1000000)⟩, ⟨279, true, (6109/40000)⟩, ⟨127, true, (193009/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨147, false, (17059/62500)⟩, ⟨678, true, (90631/500000)⟩, ⟨78, true, (225711/1000000)⟩, ⟨367, true, (57169/500000)⟩, ⟨67, true, (167669/1000000)⟩, ⟨37, true, (406621/1000000)⟩, ⟨279, true, (6109/40000)⟩, ⟨127, true, (193009/1000000)⟩, ⟨457, true, (128429/1000000)⟩, ⟨456, true, (4907/20000)⟩, ⟨378, true, (213341/1000000)⟩, ⟨268, true, (2347/25000)⟩, ⟨167, false, (81903/250000)⟩, ⟨269, true, (70437/500000)⟩, ⟨689, true, (99979/250000)⟩, ⟨47, false, (442469/1000000)⟩, ⟨179, true, (61099/500000)⟩, ⟨679, true, (21431/200000)⟩, ⟨369, false, (333821/1000000)⟩, ⟨69, true, (189603/1000000)⟩, ⟨16, true, (159883/1000000)⟩, ⟨467, true, (20289/125000)⟩, ⟨368, true, (126471/1000000)⟩, ⟨29, true, (25179/200000)⟩, ⟨137, false, (471107/1000000)⟩, ⟨79, true, (157881/1000000)⟩, ⟨178, true, (11569/100000)⟩, ⟨47, true, (86707/500000)⟩, ⟨59, true, (13837/100000)⟩, ⟨369, true, (135691/1000000)⟩, ⟨346, true, (131867/1000000)⟩, ⟨479, true, (18907/200000)⟩, ⟨248, true, (29003/250000)⟩, ⟨578, true, (409/3125)⟩, ⟨15, true, (142309/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 22, 23, 24, 25, 27, 29, 32, 43, 45, 46, 48, 49, 50, 54, 57, 59, 67, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 0, [3, 62], ⟨35, true, (178547/250000)⟩⟩, ⟨.polynomial 60, [76, 18], ⟨249, true, (141401/200000)⟩⟩, ⟨.polynomial 61, [77, 19], ⟨289, true, (141401/200000)⟩⟩, ⟨.polynomial 107, [58, 8, 87], ⟨357, false, (67303/200000)⟩⟩, ⟨.polynomial 63, [89, 24, 73], ⟨13, true, (345883/1000000)⟩⟩, ⟨.polynomial 64, [90, 87, 27], ⟨38, true, (312471/1000000)⟩⟩, ⟨.polynomial 102, [91, 25, 35], ⟨39, true, (209147/500000)⟩⟩, ⟨.polynomial 90, [34, 91, 15], ⟨45, true, (394843/1000000)⟩⟩]
def state45 : List Endpoint := [⟨45, true, (394843/1000000)⟩, ⟨39, true, (209147/500000)⟩, ⟨38, true, (312471/1000000)⟩, ⟨13, true, (345883/1000000)⟩, ⟨357, false, (67303/200000)⟩, ⟨289, true, (141401/200000)⟩, ⟨249, true, (141401/200000)⟩, ⟨35, true, (178547/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [92, 12, 70], ⟨56, true, (353669/1000000)⟩⟩, ⟨.polynomial 91, [93, 11, 42], ⟨58, true, (449591/1000000)⟩⟩, ⟨.polynomial 92, [12, 35, 70], ⟨89, true, (29787/62500)⟩⟩, ⟨.polynomial 103, [92, 86, 14], ⟨237, true, (150169/500000)⟩⟩, ⟨.polynomial 66, [93, 25, 41], ⟨239, true, (73913/200000)⟩⟩, ⟨.polynomial 1, [91, 90, 22], ⟨245, true, (8627/20000)⟩⟩, ⟨.polynomial 67, [92, 89, 35], ⟨247, true, (43539/125000)⟩⟩, ⟨.polynomial 68, [91, 22, 79], ⟨125, true, (379009/1000000)⟩⟩]
def state46 : List Endpoint := [⟨125, true, (379009/1000000)⟩, ⟨247, true, (43539/125000)⟩, ⟨245, true, (8627/20000)⟩, ⟨239, true, (73913/200000)⟩, ⟨237, true, (150169/500000)⟩, ⟨89, true, (29787/62500)⟩, ⟨58, true, (449591/1000000)⟩, ⟨56, true, (353669/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 69, [92, 22, 77], ⟨259, true, (13549/40000)⟩⟩, ⟨.polynomial 93, [92, 28, 18], ⟨278, true, (184071/500000)⟩⟩, ⟨.polynomial 2, [28, 86, 78], ⟨389, true, (399341/1000000)⟩⟩, ⟨.polynomial 71, [27, 84, 83], ⟨145, true, (314429/1000000)⟩⟩, ⟨.polynomial 72, [85, 51, 36], ⟨149, true, (309733/1000000)⟩⟩, ⟨.polynomial 74, [47, 37, 81], ⟨189, true, (41361/125000)⟩⟩, ⟨.polynomial 75, [17, 13, 107, 56, 77], ⟨16, true, (16213/100000)⟩⟩, ⟨.polynomial 3, [22, 106, 18, 51, 76], ⟨15, true, (72161/500000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (72161/500000)⟩, ⟨16, true, (16213/100000)⟩, ⟨189, true, (41361/125000)⟩, ⟨149, true, (309733/1000000)⟩, ⟨145, true, (314429/1000000)⟩, ⟨389, true, (399341/1000000)⟩, ⟨278, true, (184071/500000)⟩, ⟨259, true, (13549/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 104, [109, 52, 17, 15, 79], ⟨69, true, (601/3125)⟩⟩, ⟨.polynomial 5, [104, 102, 103, 9, 74], ⟨126, true, (118483/1000000)⟩⟩, ⟨.polynomial 6, [104, 9, 24, 103, 75], ⟨269, true, (70473/500000)⟩⟩, ⟨.polynomial 76, [105, 24, 59, 0, 75], ⟨268, true, (23483/250000)⟩⟩, ⟨.polynomial 9, [27, 97, 113, 98, 82], ⟨356, true, (178853/1000000)⟩⟩, ⟨.polynomial 12, [61, 95, 27, 96, 78], ⟨489, true, (6933/62500)⟩⟩, ⟨.polynomial 13, [103, 97, 101, 10, 72], ⟨148, true, (27981/200000)⟩⟩, ⟨.polynomial 105, [36, 107, 115, 19, 27], ⟨27, true, (12211/62500)⟩⟩]
def state48 : List Endpoint := [⟨27, true, (12211/62500)⟩, ⟨148, true, (27981/200000)⟩, ⟨489, true, (6933/62500)⟩, ⟨356, true, (178853/1000000)⟩, ⟨268, true, (23483/250000)⟩, ⟨269, true, (70473/500000)⟩, ⟨126, true, (118483/1000000)⟩, ⟨69, true, (601/3125)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 105, [37, 108, 116, 20, 89], ⟨357, true, (9907/62500)⟩⟩, ⟨.polynomial 94, [117, 15, 35, 109, 90], ⟨578, true, (4161/31250)⟩⟩, ⟨.polynomial 16, [28, 101, 24, 105, 74], ⟨48, true, (148131/1000000)⟩⟩, ⟨.polynomial 17, [115, 5, 32, 106, 74], ⟨248, true, (1451/12500)⟩⟩, ⟨.polynomial 18, [59, 15, 119, 34, 87], ⟨129, true, (126079/1000000)⟩⟩, ⟨.polynomial 19, [24, 97, 34, 105, 76], ⟨279, true, (30557/200000)⟩⟩, ⟨.polynomial 78, [36, 98, 0, 8, 81], ⟨479, true, (18923/200000)⟩⟩, ⟨.polynomial 20, [112, 30, 108, 31, 69, 15, 94], ⟨146, true, (16237/62500)⟩⟩]
def state49 : List Endpoint := [⟨146, true, (16237/62500)⟩, ⟨479, true, (18923/200000)⟩, ⟨279, true, (30557/200000)⟩, ⟨129, true, (126079/1000000)⟩, ⟨248, true, (1451/12500)⟩, ⟨48, true, (148131/1000000)⟩, ⟨578, true, (4161/31250)⟩, ⟨357, true, (9907/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 79, [114, 122, 107, 125, 111, 31, 80], ⟨46, true, (118677/1000000)⟩⟩, ⟨.polynomial 80, [19, 126, 30, 110, 124, 63, 59], ⟨18, true, (260191/1000000)⟩⟩, ⟨.polynomial 82, [6, 71, 12, 123, 40, 64, 85], ⟨346, true, (66061/500000)⟩⟩, ⟨.polynomial 27, [21, 124, 40, 112, 6, 65, 88], ⟨369, true, (135913/1000000)⟩⟩, ⟨.polynomial 106, [20, 112, 107, 49, 127, 11, 68], ⟨59, true, (140051/1000000)⟩⟩, ⟨.polynomial 32, [44, 110, 21, 117, 40, 53, 86], ⟨47, true, (175401/1000000)⟩⟩, ⟨.polynomial 108, [41, 7, 129, 118, 39, 111, 61], ⟨139, true, (42809/200000)⟩⟩, ⟨.polynomial 84, [11, 63, 17, 54, 44, 112, 95], ⟨178, true, (28987/250000)⟩⟩]
def state50 : List Endpoint := [⟨178, true, (28987/250000)⟩, ⟨139, true, (42809/200000)⟩, ⟨47, true, (175401/1000000)⟩, ⟨59, true, (140051/1000000)⟩, ⟨369, true, (135913/1000000)⟩, ⟨346, true, (66061/500000)⟩, ⟨18, true, (260191/1000000)⟩, ⟨46, true, (118677/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨178, true, (28987/250000)⟩, ⟨139, true, (42809/200000)⟩, ⟨47, true, (175401/1000000)⟩, ⟨59, true, (140051/1000000)⟩, ⟨369, true, (135913/1000000)⟩, ⟨346, true, (66061/500000)⟩, ⟨18, true, (260191/1000000)⟩, ⟨46, true, (118677/1000000)⟩, ⟨146, true, (16237/62500)⟩, ⟨479, true, (18923/200000)⟩, ⟨279, true, (30557/200000)⟩, ⟨129, true, (126079/1000000)⟩, ⟨248, true, (1451/12500)⟩, ⟨48, true, (148131/1000000)⟩, ⟨578, true, (4161/31250)⟩, ⟨357, true, (9907/62500)⟩, ⟨27, true, (12211/62500)⟩, ⟨148, true, (27981/200000)⟩, ⟨489, true, (6933/62500)⟩, ⟨356, true, (178853/1000000)⟩, ⟨268, true, (23483/250000)⟩, ⟨269, true, (70473/500000)⟩, ⟨126, true, (118483/1000000)⟩, ⟨69, true, (601/3125)⟩, ⟨15, true, (72161/500000)⟩, ⟨16, true, (16213/100000)⟩, ⟨389, true, (399341/1000000)⟩, ⟨247, true, (43539/125000)⟩, ⟨245, true, (8627/20000)⟩, ⟨56, true, (353669/1000000)⟩, ⟨38, true, (312471/1000000)⟩, ⟨13, true, (345883/1000000)⟩, ⟨289, true, (141401/200000)⟩, ⟨249, true, (141401/200000)⟩, ⟨35, true, (178547/250000)⟩, ⟨147, false, (17059/62500)⟩, ⟨678, true, (90631/500000)⟩, ⟨78, true, (225711/1000000)⟩, ⟨67, true, (167669/1000000)⟩, ⟨457, true, (128429/1000000)⟩, ⟨456, true, (4907/20000)⟩, ⟨167, false, (81903/250000)⟩, ⟨689, true, (99979/250000)⟩, ⟨179, true, (61099/500000)⟩, ⟨368, true, (126471/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨25, false, (64139402579/100000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 33, 34, 39, 42, 43, 45, 46, 47, 48, 49, 50, 52, 56, 57, 60, 62, 64, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 96, [31, 42, 1, 92, 93, 44, 63], ⟨168, true, (107341/500000)⟩⟩, ⟨.polynomial 85, [35, 44, 25, 79, 32, 72, 52], ⟨79, true, (158899/1000000)⟩⟩, ⟨.polynomial 97, [97, 9, 7], ⟨34, true, (343799/1000000)⟩⟩, ⟨.polynomial 39, [98, 28, 82], ⟨13, true, (34813/100000)⟩⟩, ⟨.polynomial 98, [99, 27, 8], ⟨39, true, (421233/1000000)⟩⟩, ⟨.polynomial 99, [42, 3, 75], ⟨89, true, (47761/100000)⟩⟩, ⟨.polynomial 43, [97, 28, 85], ⟨123, true, (304483/1000000)⟩⟩, ⟨.polynomial 44, [98, 28, 11], ⟨239, true, (369859/1000000)⟩⟩]
def state51 : List Endpoint := [⟨239, true, (369859/1000000)⟩, ⟨123, true, (304483/1000000)⟩, ⟨89, true, (47761/100000)⟩, ⟨39, true, (421233/1000000)⟩, ⟨13, true, (34813/100000)⟩, ⟨34, true, (343799/1000000)⟩, ⟨79, true, (158899/1000000)⟩, ⟨168, true, (107341/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 47, [94, 18, 79], ⟨259, true, (67757/200000)⟩⟩, ⟨.polynomial 109, [31, 29, 8], ⟨128, true, (427097/1000000)⟩⟩, ⟨.polynomial 48, [95, 30, 46], ⟨278, true, (184097/500000)⟩⟩, ⟨.polynomial 86, [93, 89, 20], ⟨349, true, (2179/5000)⟩⟩, ⟨.polynomial 49, [27, 90, 83], ⟨359, true, (5383/15625)⟩⟩, ⟨.polynomial 50, [92, 59, 54], ⟨137, false, (235449/500000)⟩⟩, ⟨.polynomial 87, [89, 23, 57], ⟨149, true, (309813/1000000)⟩⟩, ⟨.polynomial 54, [15, 58, 85], ⟨189, true, (165573/500000)⟩⟩]
def state52 : List Endpoint := [⟨189, true, (165573/500000)⟩, ⟨149, true, (309813/1000000)⟩, ⟨137, false, (235449/500000)⟩, ⟨359, true, (5383/15625)⟩, ⟨349, true, (2179/5000)⟩, ⟨278, true, (184097/500000)⟩, ⟨128, true, (427097/1000000)⟩, ⟨259, true, (67757/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 100, [32, 70], ⟨29, true, (25531/200000)⟩⟩, ⟨.polynomial 101, [4, 66], ⟨589, true, (123827/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 106, 25, 114, 48, 108, 99], ⟨368, true, (63243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [87, 105, 113, 35, 32, 31, 96], ⟨478, true, (5217/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 40, 112, 116, 22, 47, 0], ⟨467, true, (163129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [86, 40, 50, 116, 17, 45], ⟨16, true, (20413/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [87, 41, 51, 117, 17, 25], ⟨69, true, (31/160)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [88, 42, 52, 118, 86, 10], ⟨369, false, (20657/62500)⟩⟩]
def state53 : List Endpoint := [⟨369, false, (20657/62500)⟩, ⟨69, true, (31/160)⟩, ⟨16, true, (20413/125000)⟩, ⟨467, true, (163129/1000000)⟩, ⟨478, true, (5217/50000)⟩, ⟨368, true, (63243/500000)⟩, ⟨589, true, (123827/1000000)⟩, ⟨29, true, (25531/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [88, 103, 2, 119, 89, 48], ⟨56, false, (562519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [89, 104, 3, 120, 38, 106, 42], ⟨468, true, (6773/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [90, 105, 4, 121, 24, 104, 69], ⟨679, true, (107323/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [89, 66, 121, 29, 120, 12, 100], ⟨179, true, (61111/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [3, 100, 66, 122, 90, 35], ⟨47, false, (110557/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 101, 67, 123, 42, 106, 3], ⟨478, true, (20931/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [90, 109, 52, 121, 63, 18, 15], ⟨469, true, (98461/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [91, 110, 53, 122, 63, 57, 15], ⟨689, true, (400869/1000000)⟩⟩]
def state54 : List Endpoint := [⟨689, true, (400869/1000000)⟩, ⟨469, true, (98461/250000)⟩, ⟨478, true, (20931/200000)⟩, ⟨47, false, (110557/250000)⟩, ⟨179, true, (61111/500000)⟩, ⟨679, true, (107323/1000000)⟩, ⟨468, true, (6773/62500)⟩, ⟨56, false, (562519/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [91, 72, 119, 120, 65, 23], ⟨269, true, (70477/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [92, 73, 120, 121, 86, 51, 15], ⟨689, false, (151701/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [79, 13, 119, 122, 90, 69], ⟨167, false, (65479/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [93, 4, 2, 123, 47, 67], ⟨268, true, (11743/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [94, 45, 46, 63, 126, 117, 62], ⟨378, true, (53769/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [90, 5, 4, 1, 65, 114, 113], ⟨456, true, (15511/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [91, 108, 48, 27, 66, 115, 114], ⟨457, true, (129/1000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [88, 109, 117, 2, 32, 29, 50], ⟨127, true, (97059/500000)⟩⟩]
def state55 : List Endpoint := [⟨127, true, (97059/500000)⟩, ⟨457, true, (129/1000)⟩, ⟨456, true, (15511/62500)⟩, ⟨378, true, (53769/250000)⟩, ⟨268, true, (11743/125000)⟩, ⟨167, false, (65479/200000)⟩, ⟨689, false, (151701/250000)⟩, ⟨269, true, (70477/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨127, true, (97059/500000)⟩, ⟨457, true, (129/1000)⟩, ⟨456, true, (15511/62500)⟩, ⟨378, true, (53769/250000)⟩, ⟨268, true, (11743/125000)⟩, ⟨167, false, (65479/200000)⟩, ⟨689, false, (151701/250000)⟩, ⟨269, true, (70477/500000)⟩, ⟨689, true, (400869/1000000)⟩, ⟨478, true, (20931/200000)⟩, ⟨47, false, (110557/250000)⟩, ⟨179, true, (61111/500000)⟩, ⟨679, true, (107323/1000000)⟩, ⟨468, true, (6773/62500)⟩, ⟨369, false, (20657/62500)⟩, ⟨69, true, (31/160)⟩, ⟨16, true, (20413/125000)⟩, ⟨467, true, (163129/1000000)⟩, ⟨368, true, (63243/500000)⟩, ⟨29, true, (25531/200000)⟩, ⟨137, false, (235449/500000)⟩, ⟨239, true, (369859/1000000)⟩, ⟨89, true, (47761/100000)⟩, ⟨13, true, (34813/100000)⟩, ⟨34, true, (343799/1000000)⟩, ⟨79, true, (158899/1000000)⟩, ⟨168, true, (107341/500000)⟩, ⟨178, true, (28987/250000)⟩, ⟨47, true, (175401/1000000)⟩, ⟨59, true, (140051/1000000)⟩, ⟨369, true, (135913/1000000)⟩, ⟨346, true, (66061/500000)⟩, ⟨18, true, (260191/1000000)⟩, ⟨46, true, (118677/1000000)⟩, ⟨146, true, (16237/62500)⟩, ⟨479, true, (18923/200000)⟩, ⟨248, true, (1451/12500)⟩, ⟨48, true, (148131/1000000)⟩, ⟨578, true, (4161/31250)⟩, ⟨148, true, (27981/200000)⟩, ⟨356, true, (178853/1000000)⟩, ⟨15, true, (72161/500000)⟩, ⟨56, true, (353669/1000000)⟩, ⟨289, true, (141401/200000)⟩, ⟨35, true, (178547/250000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 26, 32, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 57, 59, 64, 69, 72, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [49, 69, 77, 3, 21, 43], ⟨279, true, (152827/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 74, 75, 2, 25, 45, 24], ⟨37, true, (102053/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 75, 76, 3, 35, 44, 18], ⟨67, true, (42371/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 76, 77, 4, 34, 43, 81], ⟨367, true, (114387/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [51, 15, 39, 78, 41, 36, 26], ⟨78, true, (230153/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [52, 16, 40, 79, 18, 31, 13], ⟨678, true, (18247/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,1, false⟩, [12, 75, 18, 0, 40, 45, 53], ⟨147, false, (68069/250000)⟩⟩, ⟨.polynomial 0, [3, 78], ⟨35, true, (714237/1000000)⟩⟩]
def state56 : List Endpoint := [⟨35, true, (714237/1000000)⟩, ⟨147, false, (68069/250000)⟩, ⟨678, true, (18247/100000)⟩, ⟨78, true, (230153/1000000)⟩, ⟨367, true, (114387/1000000)⟩, ⟨67, true, (42371/250000)⟩, ⟨37, true, (102053/250000)⟩, ⟨279, true, (152827/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [92, 20], ⟨249, true, (707173/1000000)⟩⟩, ⟨.polynomial 61, [93, 21], ⟨289, true, (707173/1000000)⟩⟩, ⟨.polynomial 107, [75, 8, 103], ⟨357, false, (83731/250000)⟩⟩, ⟨.polynomial 63, [105, 27, 89], ⟨13, true, (43663/125000)⟩⟩, ⟨.polynomial 64, [106, 103, 30], ⟨38, true, (156243/500000)⟩⟩, ⟨.polynomial 102, [107, 28, 43], ⟨39, true, (422663/1000000)⟩⟩, ⟨.polynomial 90, [42, 107, 15], ⟨45, true, (397401/1000000)⟩⟩, ⟨.polynomial 65, [108, 12, 86], ⟨56, true, (88871/250000)⟩⟩]
def state57 : List Endpoint := [⟨56, true, (88871/250000)⟩, ⟨45, true, (397401/1000000)⟩, ⟨39, true, (422663/1000000)⟩, ⟨38, true, (156243/500000)⟩, ⟨13, true, (43663/125000)⟩, ⟨357, false, (83731/250000)⟩, ⟨289, true, (707173/1000000)⟩, ⟨249, true, (707173/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 91, [109, 11, 54], ⟨58, true, (91261/200000)⟩⟩, ⟨.polynomial 92, [12, 42, 86], ⟨89, true, (120513/250000)⟩⟩, ⟨.polynomial 103, [108, 102, 14], ⟨237, true, (300387/1000000)⟩⟩, ⟨.polynomial 66, [109, 26, 49], ⟨239, true, (369867/1000000)⟩⟩, ⟨.polynomial 1, [107, 106, 22], ⟨245, true, (6784/15625)⟩⟩, ⟨.polynomial 67, [108, 105, 38], ⟨247, true, (349129/1000000)⟩⟩, ⟨.polynomial 68, [107, 22, 95], ⟨125, true, (190059/500000)⟩⟩, ⟨.polynomial 69, [108, 22, 93], ⟨259, true, (338827/1000000)⟩⟩]
def state58 : List Endpoint := [⟨259, true, (338827/1000000)⟩, ⟨125, true, (190059/500000)⟩, ⟨247, true, (349129/1000000)⟩, ⟨245, true, (6784/15625)⟩, ⟨239, true, (369867/1000000)⟩, ⟨237, true, (300387/1000000)⟩, ⟨89, true, (120513/250000)⟩, ⟨58, true, (91261/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 93, [108, 28, 18], ⟨278, true, (184707/500000)⟩⟩, ⟨.polynomial 2, [28, 102, 94], ⟨389, true, (100269/250000)⟩⟩, ⟨.polynomial 71, [27, 100, 99], ⟨145, true, (63/200)⟩⟩, ⟨.polynomial 72, [101, 62, 38], ⟨149, true, (309837/1000000)⟩⟩, ⟨.polynomial 74, [55, 39, 97], ⟨189, true, (33117/100000)⟩⟩, ⟨.polynomial 75, [17, 13, 123, 70, 94], ⟨16, true, (164559/1000000)⟩⟩, ⟨.polynomial 3, [22, 122, 18, 59, 93], ⟨15, true, (145667/1000000)⟩⟩, ⟨.polynomial 104, [125, 60, 17, 15, 96], ⟨69, true, (24409/125000)⟩⟩]
def state59 : List Endpoint := [⟨69, true, (24409/125000)⟩, ⟨15, true, (145667/1000000)⟩, ⟨16, true, (164559/1000000)⟩, ⟨189, true, (33117/100000)⟩, ⟨149, true, (309837/1000000)⟩, ⟨145, true, (63/200)⟩, ⟨389, true, (100269/250000)⟩, ⟨278, true, (184707/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨69, true, (24409/125000)⟩, ⟨15, true, (145667/1000000)⟩, ⟨16, true, (164559/1000000)⟩, ⟨189, true, (33117/100000)⟩, ⟨149, true, (309837/1000000)⟩, ⟨145, true, (63/200)⟩, ⟨389, true, (100269/250000)⟩, ⟨278, true, (184707/500000)⟩, ⟨259, true, (338827/1000000)⟩, ⟨125, true, (190059/500000)⟩, ⟨247, true, (349129/1000000)⟩, ⟨245, true, (6784/15625)⟩, ⟨239, true, (369867/1000000)⟩, ⟨237, true, (300387/1000000)⟩, ⟨89, true, (120513/250000)⟩, ⟨58, true, (91261/200000)⟩, ⟨56, true, (88871/250000)⟩, ⟨45, true, (397401/1000000)⟩, ⟨39, true, (422663/1000000)⟩, ⟨38, true, (156243/500000)⟩, ⟨13, true, (43663/125000)⟩, ⟨357, false, (83731/250000)⟩, ⟨289, true, (707173/1000000)⟩, ⟨249, true, (707173/1000000)⟩, ⟨35, true, (714237/1000000)⟩, ⟨147, false, (68069/250000)⟩, ⟨678, true, (18247/100000)⟩, ⟨78, true, (230153/1000000)⟩, ⟨67, true, (42371/250000)⟩, ⟨37, true, (102053/250000)⟩, ⟨127, true, (97059/500000)⟩, ⟨457, true, (129/1000)⟩, ⟨456, true, (15511/62500)⟩, ⟨167, false, (65479/200000)⟩, ⟨689, true, (400869/1000000)⟩, ⟨478, true, (20931/200000)⟩, ⟨47, false, (110557/250000)⟩, ⟨179, true, (61111/500000)⟩, ⟨369, false, (20657/62500)⟩, ⟨368, true, (63243/500000)⟩, ⟨29, true, (25531/200000)⟩, ⟨137, false, (235449/500000)⟩, ⟨369, true, (135913/1000000)⟩, ⟨346, true, (66061/500000)⟩, ⟨248, true, (1451/12500)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨24, false, (304758384631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 37, 40, 41, 42, 43, 46, 50, 51, 52, 62, 63, 68, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 5, [88, 86, 87, 9, 59], ⟨126, true, (118633/1000000)⟩⟩, ⟨.polynomial 6, [88, 9, 24, 87, 60], ⟨269, true, (70491/500000)⟩⟩, ⟨.polynomial 76, [89, 24, 46, 0, 60], ⟨268, true, (46983/500000)⟩⟩, ⟨.polynomial 9, [27, 81, 97, 82, 67], ⟨356, true, (178861/1000000)⟩⟩, ⟨.polynomial 12, [48, 79, 27, 80, 63], ⟨489, true, (1387/12500)⟩⟩, ⟨.polynomial 13, [87, 81, 85, 10, 57], ⟨148, true, (140009/1000000)⟩⟩, ⟨.polynomial 105, [35, 91, 99, 19, 27], ⟨27, true, (4919/25000)⟩⟩, ⟨.polynomial 105, [36, 92, 100, 20, 74], ⟨357, true, (993/6250)⟩⟩]
def state60 : List Endpoint := [⟨357, true, (993/6250)⟩, ⟨27, true, (4919/25000)⟩, ⟨148, true, (140009/1000000)⟩, ⟨489, true, (1387/12500)⟩, ⟨356, true, (178861/1000000)⟩, ⟨268, true, (46983/500000)⟩, ⟨269, true, (70491/500000)⟩, ⟨126, true, (118633/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 94, [101, 15, 35, 93, 75], ⟨578, true, (134433/1000000)⟩⟩, ⟨.polynomial 16, [28, 85, 24, 89, 59], ⟨48, true, (149439/1000000)⟩⟩, ⟨.polynomial 17, [99, 5, 32, 90, 59], ⟨248, true, (29027/250000)⟩⟩, ⟨.polynomial 18, [51, 15, 103, 34, 72], ⟨129, true, (12677/100000)⟩⟩, ⟨.polynomial 19, [24, 81, 34, 89, 61], ⟨279, true, (38213/250000)⟩⟩, ⟨.polynomial 78, [36, 82, 0, 8, 66], ⟨479, true, (94647/1000000)⟩⟩, ⟨.polynomial 20, [96, 30, 92, 31, 57, 15, 79], ⟨146, true, (65331/250000)⟩⟩, ⟨.polynomial 79, [98, 106, 91, 109, 95, 31, 65], ⟨46, true, (119029/1000000)⟩⟩]
def state61 : List Endpoint := [⟨46, true, (119029/1000000)⟩, ⟨146, true, (65331/250000)⟩, ⟨479, true, (94647/1000000)⟩, ⟨279, true, (38213/250000)⟩, ⟨129, true, (12677/100000)⟩, ⟨248, true, (29027/250000)⟩, ⟨48, true, (149439/1000000)⟩, ⟨578, true, (134433/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 80, [19, 110, 30, 94, 108, 55, 54], ⟨18, true, (8263/31250)⟩⟩, ⟨.polynomial 82, [6, 59, 12, 107, 40, 56, 70], ⟨346, true, (26439/200000)⟩⟩, ⟨.polynomial 27, [21, 108, 40, 96, 6, 57, 73], ⟨369, true, (136071/1000000)⟩⟩, ⟨.polynomial 106, [20, 96, 91, 48, 111, 11, 60], ⟨59, true, (70383/500000)⟩⟩, ⟨.polynomial 32, [44, 94, 21, 101, 40, 51, 71], ⟨47, true, (17657/100000)⟩⟩, ⟨.polynomial 108, [41, 7, 113, 102, 39, 95, 57], ⟨139, true, (215837/1000000)⟩⟩, ⟨.polynomial 84, [11, 59, 17, 52, 44, 96, 80], ⟨178, true, (116121/1000000)⟩⟩, ⟨.polynomial 96, [43, 57, 1, 114, 115, 62, 86], ⟨168, true, (108521/500000)⟩⟩]
def state62 : List Endpoint := [⟨168, true, (108521/500000)⟩, ⟨178, true, (116121/1000000)⟩, ⟨139, true, (215837/1000000)⟩, ⟨47, true, (17657/100000)⟩, ⟨59, true, (70383/500000)⟩, ⟨369, true, (136071/1000000)⟩, ⟨346, true, (26439/200000)⟩, ⟨18, true, (8263/31250)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 85, [48, 61, 25, 101, 44, 94, 75], ⟨79, true, (159457/1000000)⟩⟩, ⟨.polynomial 36, [18, 118, 110], ⟨25, true, (9569/25000)⟩⟩, ⟨.polynomial 97, [120, 10, 8], ⟨34, true, (10757/31250)⟩⟩, ⟨.polynomial 39, [121, 29, 105], ⟨13, true, (350559/1000000)⟩⟩, ⟨.polynomial 98, [122, 28, 9], ⟨39, true, (424343/1000000)⟩⟩, ⟨.polynomial 99, [56, 4, 98], ⟨89, true, (48261/100000)⟩⟩, ⟨.polynomial 43, [120, 29, 108], ⟨123, true, (304633/1000000)⟩⟩, ⟨.polynomial 44, [121, 29, 12], ⟨239, true, (370053/1000000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (370053/1000000)⟩, ⟨123, true, (304633/1000000)⟩, ⟨89, true, (48261/100000)⟩, ⟨39, true, (424343/1000000)⟩, ⟨13, true, (350559/1000000)⟩, ⟨34, true, (10757/31250)⟩, ⟨25, true, (9569/25000)⟩, ⟨79, true, (159457/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 47, [117, 19, 102], ⟨259, true, (84713/250000)⟩⟩, ⟨.polynomial 109, [32, 30, 9], ⟨128, true, (429641/1000000)⟩⟩, ⟨.polynomial 48, [118, 31, 60], ⟨278, true, (92359/250000)⟩⟩, ⟨.polynomial 86, [116, 112, 21], ⟨349, true, (54479/125000)⟩⟩, ⟨.polynomial 49, [28, 113, 106], ⟨359, true, (4311/12500)⟩⟩, ⟨.polynomial 50, [115, 83, 70], ⟨137, false, (470681/1000000)⟩⟩, ⟨.polynomial 87, [112, 24, 75], ⟨149, true, (309869/1000000)⟩⟩, ⟨.polynomial 54, [16, 76, 108], ⟨189, true, (331343/1000000)⟩⟩]
def state64 : List Endpoint := [⟨189, true, (331343/1000000)⟩, ⟨149, true, (309869/1000000)⟩, ⟨137, false, (470681/1000000)⟩, ⟨359, true, (4311/12500)⟩, ⟨349, true, (54479/125000)⟩, ⟨278, true, (92359/250000)⟩, ⟨128, true, (429641/1000000)⟩, ⟨259, true, (84713/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 100, [33, 94], ⟨29, true, (128559/1000000)⟩⟩, ⟨.polynomial 101, [4, 90], ⟨589, true, (3099/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [110, 129, 26, 137, 61, 131, 122], ⟨368, true, (126489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [109, 40, 134, 138, 22, 53, 78], ⟨467, true, (163703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [109, 40, 60, 138, 16, 45], ⟨16, true, (82621/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [110, 41, 61, 139, 16, 25], ⟨69, true, (98033/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [111, 42, 62, 140, 109, 9], ⟨369, false, (20547/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [112, 39, 140, 76, 144, 21], ⟨27, true, (49303/250000)⟩⟩]
def state65 : List Endpoint := [⟨27, true, (49303/250000)⟩, ⟨369, false, (20547/62500)⟩, ⟨69, true, (98033/500000)⟩, ⟨16, true, (82621/500000)⟩, ⟨467, true, (163703/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨589, true, (3099/25000)⟩, ⟨29, true, (128559/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨27, true, (49303/250000)⟩, ⟨369, false, (20547/62500)⟩, ⟨69, true, (98033/500000)⟩, ⟨16, true, (82621/500000)⟩, ⟨467, true, (163703/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨589, true, (3099/25000)⟩, ⟨29, true, (128559/1000000)⟩, ⟨189, true, (331343/1000000)⟩, ⟨149, true, (309869/1000000)⟩, ⟨137, false, (470681/1000000)⟩, ⟨349, true, (54479/125000)⟩, ⟨278, true, (92359/250000)⟩, ⟨128, true, (429641/1000000)⟩, ⟨259, true, (84713/250000)⟩, ⟨239, true, (370053/1000000)⟩, ⟨123, true, (304633/1000000)⟩, ⟨89, true, (48261/100000)⟩, ⟨13, true, (350559/1000000)⟩, ⟨34, true, (10757/31250)⟩, ⟨79, true, (159457/1000000)⟩, ⟨168, true, (108521/500000)⟩, ⟨178, true, (116121/1000000)⟩, ⟨47, true, (17657/100000)⟩, ⟨59, true, (70383/500000)⟩, ⟨369, true, (136071/1000000)⟩, ⟨346, true, (26439/200000)⟩, ⟨18, true, (8263/31250)⟩, ⟨46, true, (119029/1000000)⟩, ⟨146, true, (65331/250000)⟩, ⟨479, true, (94647/1000000)⟩, ⟨279, true, (38213/250000)⟩, ⟨129, true, (12677/100000)⟩, ⟨248, true, (29027/250000)⟩, ⟨48, true, (149439/1000000)⟩, ⟨578, true, (134433/1000000)⟩, ⟨148, true, (140009/1000000)⟩, ⟨489, true, (1387/12500)⟩, ⟨356, true, (178861/1000000)⟩, ⟨126, true, (118633/1000000)⟩, ⟨15, true, (145667/1000000)⟩, ⟨389, true, (100269/250000)⟩, ⟨247, true, (349129/1000000)⟩, ⟨245, true, (6784/15625)⟩, ⟨56, true, (88871/250000)⟩, ⟨289, true, (707173/1000000)⟩, ⟨249, true, (707173/1000000)⟩, ⟨35, true, (714237/1000000)⟩, ⟨147, false, (68069/250000)⟩, ⟨67, true, (42371/250000)⟩, ⟨457, true, (129/1000)⟩, ⟨456, true, (15511/62500)⟩, ⟨179, true, (61111/500000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 47, 49, 54, 58, 59, 64, 70, 71, 72, 73, 76, 79, 80, 85, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [72, 85, 3, 101, 73, 40], ⟨56, false, (140579/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [73, 86, 4, 102, 35, 88, 37], ⟨468, true, (108581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 87, 5, 103, 22, 86, 54], ⟨679, true, (107411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 53, 103, 26, 102, 12, 82], ⟨179, true, (12223/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [3, 82, 53, 104, 74, 32], ⟨47, false, (2763/6250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 83, 54, 105, 39, 88, 3], ⟨478, true, (104911/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 91, 45, 103, 52, 17, 15], ⟨469, true, (393943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 92, 46, 104, 52, 48, 15], ⟨689, true, (200687/500000)⟩⟩]
def state66 : List Endpoint := [⟨689, true, (200687/500000)⟩, ⟨469, true, (393943/1000000)⟩, ⟨478, true, (104911/1000000)⟩, ⟨47, false, (2763/6250)⟩, ⟨179, true, (12223/100000)⟩, ⟨679, true, (107411/1000000)⟩, ⟨468, true, (108581/1000000)⟩, ⟨56, false, (140579/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 59, 101, 102, 54, 22], ⟨269, true, (28197/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [76, 60, 102, 103, 70, 46, 15], ⟨689, false, (303391/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [63, 14, 101, 104, 74, 58], ⟨167, false, (327287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [77, 4, 2, 105, 44, 56], ⟨268, true, (93971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [78, 42, 43, 54, 108, 99, 53], ⟨378, true, (43211/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [74, 5, 4, 1, 56, 96, 95], ⟨456, true, (24967/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [75, 90, 45, 26, 57, 97, 96], ⟨457, true, (129301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [72, 91, 99, 2, 31, 28, 47], ⟨127, true, (38999/200000)⟩⟩]
def state67 : List Endpoint := [⟨127, true, (38999/200000)⟩, ⟨457, true, (129301/1000000)⟩, ⟨456, true, (24967/100000)⟩, ⟨378, true, (43211/200000)⟩, ⟨268, true, (93971/1000000)⟩, ⟨167, false, (327287/1000000)⟩, ⟨689, false, (303391/500000)⟩, ⟨269, true, (28197/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [73, 92, 100, 3, 31, 61], ⟨279, true, (76439/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 97, 98, 2, 36, 64, 35], ⟨37, true, (102263/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [74, 98, 99, 3, 46, 62, 21], ⟨67, true, (170489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [75, 99, 100, 4, 45, 57, 104], ⟨367, true, (143/1250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [75, 16, 50, 101, 54, 47, 37], ⟨78, true, (2327/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [76, 17, 51, 102, 19, 42, 13], ⟨678, true, (45787/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,1, false⟩, [12, 98, 19, 0, 51, 58, 77], ⟨147, false, (271921/1000000)⟩⟩, ⟨.polynomial 0, [3, 101], ⟨35, true, (2857/4000)⟩⟩]
def state68 : List Endpoint := [⟨35, true, (2857/4000)⟩, ⟨147, false, (271921/1000000)⟩, ⟨678, true, (45787/250000)⟩, ⟨78, true, (2327/10000)⟩, ⟨367, true, (143/1250)⟩, ⟨67, true, (170489/1000000)⟩, ⟨37, true, (102263/250000)⟩, ⟨279, true, (76439/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨35, true, (2857/4000)⟩, ⟨147, false, (271921/1000000)⟩, ⟨678, true, (45787/250000)⟩, ⟨78, true, (2327/10000)⟩, ⟨367, true, (143/1250)⟩, ⟨67, true, (170489/1000000)⟩, ⟨37, true, (102263/250000)⟩, ⟨279, true, (76439/500000)⟩, ⟨127, true, (38999/200000)⟩, ⟨457, true, (129301/1000000)⟩, ⟨456, true, (24967/100000)⟩, ⟨378, true, (43211/200000)⟩, ⟨268, true, (93971/1000000)⟩, ⟨167, false, (327287/1000000)⟩, ⟨269, true, (28197/200000)⟩, ⟨689, true, (200687/500000)⟩, ⟨478, true, (104911/1000000)⟩, ⟨47, false, (2763/6250)⟩, ⟨179, true, (12223/100000)⟩, ⟨679, true, (107411/1000000)⟩, ⟨27, true, (49303/250000)⟩, ⟨369, false, (20547/62500)⟩, ⟨69, true, (98033/500000)⟩, ⟨16, true, (82621/500000)⟩, ⟨467, true, (163703/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨29, true, (128559/1000000)⟩, ⟨137, false, (470681/1000000)⟩, ⟨79, true, (159457/1000000)⟩, ⟨178, true, (116121/1000000)⟩, ⟨59, true, (70383/500000)⟩, ⟨369, true, (136071/1000000)⟩, ⟨479, true, (94647/1000000)⟩, ⟨248, true, (29027/250000)⟩, ⟨578, true, (134433/1000000)⟩, ⟨15, true, (145667/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨345, true, (20483/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 31, 34, 44, 46, 48, 49, 54, 57, 59, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 60, [74, 19], ⟨249, true, (707261/1000000)⟩⟩, ⟨.polynomial 61, [75, 20], ⟨289, true, (707261/1000000)⟩⟩, ⟨.polynomial 62, [22, 85, 77], ⟨25, true, (95803/250000)⟩⟩, ⟨.polynomial 63, [87, 26, 71], ⟨13, true, (175621/500000)⟩⟩, ⟨.polynomial 64, [88, 85, 29], ⟨38, true, (312489/1000000)⟩⟩, ⟨.polynomial 102, [89, 27, 36], ⟨39, true, (425137/1000000)⟩⟩, ⟨.polynomial 65, [89, 11, 67], ⟨56, true, (356489/1000000)⟩⟩, ⟨.polynomial 91, [90, 10, 41], ⟨58, true, (460133/1000000)⟩⟩]
def state69 : List Endpoint := [⟨58, true, (460133/1000000)⟩, ⟨56, true, (356489/1000000)⟩, ⟨39, true, (425137/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨13, true, (175621/500000)⟩, ⟨25, true, (95803/250000)⟩, ⟨289, true, (707261/1000000)⟩, ⟨249, true, (707261/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 92, [11, 36, 67], ⟨89, true, (485157/1000000)⟩⟩, ⟨.polynomial 103, [89, 83, 13], ⟨237, true, (751/2500)⟩⟩, ⟨.polynomial 66, [90, 24, 41], ⟨239, true, (46257/125000)⟩⟩, ⟨.polynomial 1, [88, 87, 21], ⟨245, true, (43567/100000)⟩⟩, ⟨.polynomial 67, [89, 86, 36], ⟨247, true, (349703/1000000)⟩⟩, ⟨.polynomial 68, [88, 21, 76], ⟨125, true, (76199/200000)⟩⟩, ⟨.polynomial 69, [89, 21, 74], ⟨259, true, (169439/500000)⟩⟩, ⟨.polynomial 93, [89, 27, 17], ⟨278, true, (370119/1000000)⟩⟩]
def state70 : List Endpoint := [⟨278, true, (370119/1000000)⟩, ⟨259, true, (169439/500000)⟩, ⟨125, true, (76199/200000)⟩, ⟨247, true, (349703/1000000)⟩, ⟨245, true, (43567/100000)⟩, ⟨239, true, (46257/125000)⟩, ⟨237, true, (751/2500)⟩, ⟨89, true, (485157/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 2, [27, 83, 75], ⟨389, true, (80411/200000)⟩⟩, ⟨.polynomial 71, [26, 81, 80], ⟨145, true, (315301/1000000)⟩⟩, ⟨.polynomial 72, [82, 50, 36], ⟨149, true, (309877/1000000)⟩⟩, ⟨.polynomial 74, [48, 37, 78], ⟨189, true, (331351/1000000)⟩⟩, ⟨.polynomial 110, [107, 103, 17, 26, 76], ⟨27, true, (197817/1000000)⟩⟩, ⟨.polynomial 75, [17, 14, 105, 56, 77], ⟨16, true, (82977/500000)⟩⟩, ⟨.polynomial 3, [22, 104, 18, 52, 76], ⟨15, true, (146329/1000000)⟩⟩, ⟨.polynomial 104, [107, 53, 17, 16, 79], ⟨69, true, (39383/200000)⟩⟩]
def state71 : List Endpoint := [⟨69, true, (39383/200000)⟩, ⟨15, true, (146329/1000000)⟩, ⟨16, true, (82977/500000)⟩, ⟨27, true, (197817/1000000)⟩, ⟨189, true, (331351/1000000)⟩, ⟨149, true, (309877/1000000)⟩, ⟨145, true, (315301/1000000)⟩, ⟨389, true, (80411/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 5, [102, 100, 101, 10, 74], ⟨126, true, (118751/1000000)⟩⟩, ⟨.polynomial 6, [102, 10, 24, 101, 75], ⟨269, true, (141001/1000000)⟩⟩, ⟨.polynomial 76, [103, 24, 59, 0, 75], ⟨268, true, (46991/500000)⟩⟩, ⟨.polynomial 9, [27, 95, 111, 96, 82], ⟨356, true, (178863/1000000)⟩⟩, ⟨.polynomial 12, [61, 93, 27, 94, 78], ⟨489, true, (4439/40000)⟩⟩, ⟨.polynomial 13, [101, 95, 99, 11, 72], ⟨148, true, (4377/31250)⟩⟩, ⟨.polynomial 105, [36, 105, 113, 20, 88], ⟨357, true, (159071/1000000)⟩⟩, ⟨.polynomial 94, [114, 15, 34, 106, 89], ⟨578, true, (67581/500000)⟩⟩]
def state72 : List Endpoint := [⟨578, true, (67581/500000)⟩, ⟨357, true, (159071/1000000)⟩, ⟨148, true, (4377/31250)⟩, ⟨489, true, (4439/40000)⟩, ⟨356, true, (178863/1000000)⟩, ⟨268, true, (46991/500000)⟩, ⟨269, true, (141001/1000000)⟩, ⟨126, true, (118751/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 16, [27, 98, 24, 102, 73], ⟨48, true, (18773/125000)⟩⟩, ⟨.polynomial 17, [112, 4, 31, 103, 73], ⟨248, true, (116123/1000000)⟩⟩, ⟨.polynomial 18, [60, 15, 116, 33, 86], ⟨129, true, (127123/1000000)⟩⟩, ⟨.polynomial 19, [24, 94, 33, 102, 75], ⟨279, true, (152891/1000000)⟩⟩, ⟨.polynomial 78, [35, 95, 0, 7, 80], ⟨479, true, (11833/125000)⟩⟩, ⟨.polynomial 79, [110, 118, 103, 121, 107, 30, 78], ⟨46, true, (4769/40000)⟩⟩, ⟨.polynomial 80, [18, 122, 29, 106, 120, 63, 59], ⟨18, true, (133381/500000)⟩⟩, ⟨.polynomial 82, [5, 70, 10, 119, 38, 64, 83], ⟨346, true, (33059/250000)⟩⟩]
def state73 : List Endpoint := [⟨346, true, (33059/250000)⟩, ⟨18, true, (133381/500000)⟩, ⟨46, true, (4769/40000)⟩, ⟨479, true, (11833/125000)⟩, ⟨279, true, (152891/1000000)⟩, ⟨129, true, (127123/1000000)⟩, ⟨248, true, (116123/1000000)⟩, ⟨48, true, (18773/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 27, [20, 120, 38, 108, 5, 65, 86], ⟨369, true, (34039/250000)⟩⟩, ⟨.polynomial 106, [18, 108, 103, 47, 123, 10, 68], ⟨59, true, (28233/200000)⟩⟩, ⟨.polynomial 32, [42, 106, 19, 113, 38, 51, 84], ⟨47, true, (177193/1000000)⟩⟩, ⟨.polynomial 108, [39, 6, 125, 114, 37, 107, 60], ⟨139, true, (108429/500000)⟩⟩, ⟨.polynomial 84, [10, 62, 15, 52, 42, 108, 93], ⟨178, true, (14531/125000)⟩⟩, ⟨.polynomial 96, [41, 60, 1, 126, 127, 70, 99], ⟨168, true, (3412/15625)⟩⟩, ⟨.polynomial 85, [46, 64, 23, 113, 42, 106, 88], ⟨79, true, (79877/500000)⟩⟩, ⟨.polynomial 36, [26, 130, 122], ⟨25, true, (383817/1000000)⟩⟩]
def state74 : List Endpoint := [⟨25, true, (383817/1000000)⟩, ⟨79, true, (79877/500000)⟩, ⟨168, true, (3412/15625)⟩, ⟨178, true, (14531/125000)⟩, ⟨139, true, (108429/500000)⟩, ⟨47, true, (177193/1000000)⟩, ⟨59, true, (28233/200000)⟩, ⟨369, true, (34039/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨25, true, (383817/1000000)⟩, ⟨79, true, (79877/500000)⟩, ⟨168, true, (3412/15625)⟩, ⟨178, true, (14531/125000)⟩, ⟨47, true, (177193/1000000)⟩, ⟨59, true, (28233/200000)⟩, ⟨369, true, (34039/250000)⟩, ⟨346, true, (33059/250000)⟩, ⟨18, true, (133381/500000)⟩, ⟨46, true, (4769/40000)⟩, ⟨479, true, (11833/125000)⟩, ⟨279, true, (152891/1000000)⟩, ⟨129, true, (127123/1000000)⟩, ⟨248, true, (116123/1000000)⟩, ⟨48, true, (18773/125000)⟩, ⟨578, true, (67581/500000)⟩, ⟨357, true, (159071/1000000)⟩, ⟨148, true, (4377/31250)⟩, ⟨356, true, (178863/1000000)⟩, ⟨268, true, (46991/500000)⟩, ⟨269, true, (141001/1000000)⟩, ⟨126, true, (118751/1000000)⟩, ⟨69, true, (39383/200000)⟩, ⟨15, true, (146329/1000000)⟩, ⟨16, true, (82977/500000)⟩, ⟨27, true, (197817/1000000)⟩, ⟨389, true, (80411/200000)⟩, ⟨247, true, (349703/1000000)⟩, ⟨245, true, (43567/100000)⟩, ⟨56, true, (356489/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨289, true, (707261/1000000)⟩, ⟨249, true, (707261/1000000)⟩, ⟨35, true, (2857/4000)⟩, ⟨147, false, (271921/1000000)⟩, ⟨678, true, (45787/250000)⟩, ⟨78, true, (2327/10000)⟩, ⟨67, true, (170489/1000000)⟩, ⟨37, true, (102263/250000)⟩, ⟨457, true, (129301/1000000)⟩, ⟨456, true, (24967/100000)⟩, ⟨167, false, (327287/1000000)⟩, ⟨478, true, (104911/1000000)⟩, ⟨179, true, (12223/100000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨247, false, (578283/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨127, false, (208959682269/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 31, 35, 36, 41, 43, 46, 47, 48, 49, 50, 51, 53, 54, 57, 58, 61, 64, 66, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 97, [92, 9, 7], ⟨34, true, (344461/1000000)⟩⟩, ⟨.polynomial 39, [93, 25, 78], ⟨13, true, (175977/500000)⟩⟩, ⟨.polynomial 98, [94, 24, 8], ⟨39, true, (426071/1000000)⟩⟩, ⟨.polynomial 99, [39, 4, 71], ⟨89, true, (242727/500000)⟩⟩, ⟨.polynomial 43, [92, 25, 81], ⟨123, true, (304751/1000000)⟩⟩, ⟨.polynomial 44, [93, 25, 11], ⟨239, true, (370157/1000000)⟩⟩, ⟨.polynomial 47, [89, 17, 75], ⟨259, true, (338891/1000000)⟩⟩, ⟨.polynomial 109, [28, 26, 9], ⟨128, true, (431101/1000000)⟩⟩]
def state75 : List Endpoint := [⟨128, true, (431101/1000000)⟩, ⟨259, true, (338891/1000000)⟩, ⟨239, true, (370157/1000000)⟩, ⟨123, true, (304751/1000000)⟩, ⟨89, true, (242727/500000)⟩, ⟨39, true, (426071/1000000)⟩, ⟨13, true, (175977/500000)⟩, ⟨34, true, (344461/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 48, [90, 27, 43], ⟨278, true, (37013/100000)⟩⟩, ⟨.polynomial 86, [89, 85, 19], ⟨349, true, (435849/1000000)⟩⟩, ⟨.polynomial 49, [26, 86, 79], ⟨359, true, (345071/1000000)⟩⟩, ⟨.polynomial 50, [88, 57, 52], ⟨137, false, (470573/1000000)⟩⟩, ⟨.polynomial 87, [85, 22, 55], ⟨149, true, (154947/500000)⟩⟩, ⟨.polynomial 54, [16, 56, 81], ⟨189, true, (165739/500000)⟩⟩, ⟨.polynomial 100, [39, 68], ⟨29, true, (517/4000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 34, 104, 108, 19, 42, 57], ⟨467, true, (16409/100000)⟩⟩]
def state76 : List Endpoint := [⟨467, true, (16409/100000)⟩, ⟨29, true, (517/4000)⟩, ⟨189, true, (165739/500000)⟩, ⟨149, true, (154947/500000)⟩, ⟨137, false, (470573/1000000)⟩, ⟨359, true, (345071/1000000)⟩, ⟨349, true, (435849/1000000)⟩, ⟨278, true, (37013/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [81, 34, 45, 108, 14, 39], ⟨16, true, (41583/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [82, 35, 46, 109, 14, 22], ⟨69, true, (197357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [83, 36, 47, 110, 81, 7], ⟨369, false, (327779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [84, 35, 110, 57, 114, 19], ⟨27, true, (198113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [84, 97, 3, 112, 85, 43], ⟨56, false, (70277/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [85, 98, 4, 113, 35, 100, 38], ⟨468, true, (108701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 99, 5, 114, 23, 98, 65], ⟨679, true, (107457/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [85, 62, 114, 27, 113, 10, 94], ⟨179, true, (122233/1000000)⟩⟩]
def state77 : List Endpoint := [⟨179, true, (122233/1000000)⟩, ⟨679, true, (107457/1000000)⟩, ⟨468, true, (108701/1000000)⟩, ⟨56, false, (70277/125000)⟩, ⟨27, true, (198113/1000000)⟩, ⟨369, false, (327779/1000000)⟩, ⟨69, true, (197357/1000000)⟩, ⟨16, true, (41583/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [3, 94, 61, 115, 86, 33], ⟨47, false, (442003/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 95, 62, 116, 39, 100, 3], ⟨478, true, (3283/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [86, 103, 47, 114, 58, 16, 13], ⟨469, true, (197/500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 104, 48, 115, 58, 53, 13], ⟨689, true, (200839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [87, 68, 112, 113, 60, 21], ⟨269, true, (141003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [74, 13, 111, 114, 85, 63], ⟨167, false, (32723/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [88, 3, 1, 115, 43, 61], ⟨268, true, (18797/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [89, 41, 42, 58, 118, 110, 57], ⟨378, true, (216649/1000000)⟩⟩]
def state78 : List Endpoint := [⟨378, true, (216649/1000000)⟩, ⟨268, true, (18797/200000)⟩, ⟨167, false, (32723/100000)⟩, ⟨269, true, (141003/1000000)⟩, ⟨689, true, (200839/500000)⟩, ⟨469, true, (197/500)⟩, ⟨478, true, (3283/31250)⟩, ⟨47, false, (442003/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨378, true, (216649/1000000)⟩, ⟨268, true, (18797/200000)⟩, ⟨167, false, (32723/100000)⟩, ⟨269, true, (141003/1000000)⟩, ⟨689, true, (200839/500000)⟩, ⟨478, true, (3283/31250)⟩, ⟨47, false, (442003/1000000)⟩, ⟨179, true, (122233/1000000)⟩, ⟨679, true, (107457/1000000)⟩, ⟨468, true, (108701/1000000)⟩, ⟨27, true, (198113/1000000)⟩, ⟨369, false, (327779/1000000)⟩, ⟨69, true, (197357/1000000)⟩, ⟨16, true, (41583/250000)⟩, ⟨467, true, (16409/100000)⟩, ⟨29, true, (517/4000)⟩, ⟨137, false, (470573/1000000)⟩, ⟨278, true, (37013/100000)⟩, ⟨128, true, (431101/1000000)⟩, ⟨239, true, (370157/1000000)⟩, ⟨123, true, (304751/1000000)⟩, ⟨89, true, (242727/500000)⟩, ⟨13, true, (175977/500000)⟩, ⟨34, true, (344461/1000000)⟩, ⟨79, true, (79877/500000)⟩, ⟨168, true, (3412/15625)⟩, ⟨178, true, (14531/125000)⟩, ⟨59, true, (28233/200000)⟩, ⟨369, true, (34039/250000)⟩, ⟨346, true, (33059/250000)⟩, ⟨18, true, (133381/500000)⟩, ⟨46, true, (4769/40000)⟩, ⟨479, true, (11833/125000)⟩, ⟨279, true, (152891/1000000)⟩, ⟨129, true, (127123/1000000)⟩, ⟨248, true, (116123/1000000)⟩, ⟨48, true, (18773/125000)⟩, ⟨578, true, (67581/500000)⟩, ⟨356, true, (178863/1000000)⟩, ⟨15, true, (146329/1000000)⟩, ⟨245, true, (43567/100000)⟩, ⟨56, true, (356489/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨289, true, (707261/1000000)⟩, ⟨35, true, (2857/4000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 23, 24, 26, 27, 28, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 55, 60, 61, 62, 63, 65, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [53, 4, 3, 1, 40, 74, 73], ⟨456, true, (10019/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 68, 34, 18, 41, 75, 74], ⟨457, true, (6473/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [51, 69, 77, 2, 22, 20, 36], ⟨127, true, (12217/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [52, 70, 78, 3, 22, 46], ⟨279, true, (76453/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 75, 76, 2, 27, 48, 26], ⟨37, true, (51191/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 76, 77, 3, 36, 46, 18], ⟨67, true, (3421/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 77, 78, 4, 35, 44, 82], ⟨367, true, (14301/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [54, 14, 39, 79, 43, 37, 28], ⟨78, true, (234139/1000000)⟩⟩]
def state79 : List Endpoint := [⟨78, true, (234139/1000000)⟩, ⟨367, true, (14301/125000)⟩, ⟨67, true, (3421/20000)⟩, ⟨37, true, (51191/125000)⟩, ⟨279, true, (76453/500000)⟩, ⟨127, true, (12217/62500)⟩, ⟨457, true, (6473/50000)⟩, ⟨456, true, (10019/40000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 15, 40, 80, 17, 33, 12], ⟨678, true, (183533/1000000)⟩⟩, ⟨.polynomial 0, [2, 78], ⟨35, true, (357129/500000)⟩⟩, ⟨.polynomial 60, [91, 18], ⟨249, true, (707307/1000000)⟩⟩, ⟨.polynomial 61, [92, 19], ⟨289, true, (707307/1000000)⟩⟩, ⟨.polynomial 62, [22, 102, 94], ⟨25, true, (384113/1000000)⟩⟩, ⟨.polynomial 63, [104, 26, 89], ⟨13, true, (88083/250000)⟩⟩, ⟨.polynomial 102, [105, 26, 42], ⟨39, true, (426513/1000000)⟩⟩, ⟨.polynomial 65, [105, 9, 84], ⟨56, true, (7141/20000)⟩⟩]
def state80 : List Endpoint := [⟨56, true, (7141/20000)⟩, ⟨39, true, (426513/1000000)⟩, ⟨13, true, (88083/250000)⟩, ⟨25, true, (384113/1000000)⟩, ⟨289, true, (707307/1000000)⟩, ⟨249, true, (707307/1000000)⟩, ⟨35, true, (357129/500000)⟩, ⟨678, true, (183533/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 91, [106, 8, 53], ⟨58, true, (462301/1000000)⟩⟩, ⟨.polynomial 92, [9, 41, 84], ⟨89, true, (486893/1000000)⟩⟩, ⟨.polynomial 103, [105, 99, 11], ⟨237, true, (37551/125000)⟩⟩, ⟨.polynomial 66, [106, 22, 47], ⟨239, true, (370159/1000000)⟩⟩, ⟨.polynomial 1, [104, 103, 19], ⟨245, true, (17459/40000)⟩⟩, ⟨.polynomial 67, [105, 102, 35], ⟨247, true, (35009/100000)⟩⟩, ⟨.polynomial 68, [104, 19, 93], ⟨125, true, (11921/31250)⟩⟩, ⟨.polynomial 69, [105, 19, 91], ⟨259, true, (169453/500000)⟩⟩]
def state81 : List Endpoint := [⟨259, true, (169453/500000)⟩, ⟨125, true, (11921/31250)⟩, ⟨247, true, (35009/100000)⟩, ⟨245, true, (17459/40000)⟩, ⟨239, true, (370159/1000000)⟩, ⟨237, true, (37551/125000)⟩, ⟨89, true, (486893/1000000)⟩, ⟨58, true, (462301/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 93, [105, 25, 15], ⟨278, true, (185259/500000)⟩⟩, ⟨.polynomial 2, [25, 100, 92], ⟨389, true, (402649/1000000)⟩⟩, ⟨.polynomial 71, [24, 98, 97], ⟨145, true, (15773/50000)⟩⟩, ⟨.polynomial 72, [99, 59, 34], ⟨149, true, (309897/1000000)⟩⟩, ⟨.polynomial 74, [54, 35, 95], ⟨189, true, (331481/1000000)⟩⟩, ⟨.polynomial 110, [123, 119, 16, 24, 93], ⟨27, true, (198477/1000000)⟩⟩, ⟨.polynomial 75, [16, 14, 121, 69, 94], ⟨16, true, (166729/1000000)⟩⟩, ⟨.polynomial 3, [21, 120, 17, 58, 93], ⟨15, true, (146701/1000000)⟩⟩]
def state82 : List Endpoint := [⟨15, true, (146701/1000000)⟩, ⟨16, true, (166729/1000000)⟩, ⟨27, true, (198477/1000000)⟩, ⟨189, true, (331481/1000000)⟩, ⟨149, true, (309897/1000000)⟩, ⟨145, true, (15773/50000)⟩, ⟨389, true, (402649/1000000)⟩, ⟨278, true, (185259/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨15, true, (146701/1000000)⟩, ⟨16, true, (166729/1000000)⟩, ⟨27, true, (198477/1000000)⟩, ⟨189, true, (331481/1000000)⟩, ⟨149, true, (309897/1000000)⟩, ⟨145, true, (15773/50000)⟩, ⟨389, true, (402649/1000000)⟩, ⟨278, true, (185259/500000)⟩, ⟨259, true, (169453/500000)⟩, ⟨125, true, (11921/31250)⟩, ⟨247, true, (35009/100000)⟩, ⟨245, true, (17459/40000)⟩, ⟨239, true, (370159/1000000)⟩, ⟨237, true, (37551/125000)⟩, ⟨89, true, (486893/1000000)⟩, ⟨58, true, (462301/1000000)⟩, ⟨56, true, (7141/20000)⟩, ⟨39, true, (426513/1000000)⟩, ⟨13, true, (88083/250000)⟩, ⟨25, true, (384113/1000000)⟩, ⟨289, true, (707307/1000000)⟩, ⟨249, true, (707307/1000000)⟩, ⟨35, true, (357129/500000)⟩, ⟨678, true, (183533/1000000)⟩, ⟨78, true, (234139/1000000)⟩, ⟨67, true, (3421/20000)⟩, ⟨37, true, (51191/125000)⟩, ⟨127, true, (12217/62500)⟩, ⟨457, true, (6473/50000)⟩, ⟨456, true, (10019/40000)⟩, ⟨167, false, (32723/100000)⟩, ⟨689, true, (200839/500000)⟩, ⟨478, true, (3283/31250)⟩, ⟨47, false, (442003/1000000)⟩, ⟨179, true, (122233/1000000)⟩, ⟨468, true, (108701/1000000)⟩, ⟨369, false, (327779/1000000)⟩, ⟨29, true, (517/4000)⟩, ⟨137, false, (470573/1000000)⟩, ⟨59, true, (28233/200000)⟩, ⟨369, true, (34039/250000)⟩, ⟨248, true, (116123/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨367, false, (118143/500000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨345, false, (128124851333/250000000000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨134, true, (57069616039/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 34, 36, 37, 38, 39, 41, 43, 47, 48, 59, 60, 67, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 104, [89, 39, 17, 16, 62], ⟨69, true, (24729/125000)⟩⟩, ⟨.polynomial 5, [84, 82, 83, 10, 57], ⟨126, true, (23763/200000)⟩⟩, ⟨.polynomial 6, [84, 10, 23, 83, 58], ⟨269, true, (141011/1000000)⟩⟩, ⟨.polynomial 76, [85, 23, 44, 0, 58], ⟨268, true, (93991/1000000)⟩⟩, ⟨.polynomial 9, [26, 78, 93, 79, 65], ⟨356, true, (11179/62500)⟩⟩, ⟨.polynomial 12, [46, 76, 26, 77, 61], ⟨489, true, (13873/125000)⟩⟩, ⟨.polynomial 13, [84, 78, 82, 11, 56], ⟨148, true, (35023/250000)⟩⟩, ⟨.polynomial 105, [33, 87, 95, 20, 71], ⟨357, true, (7959/50000)⟩⟩]
def state83 : List Endpoint := [⟨357, true, (7959/50000)⟩, ⟨148, true, (35023/250000)⟩, ⟨489, true, (13873/125000)⟩, ⟨356, true, (11179/62500)⟩, ⟨268, true, (93991/1000000)⟩, ⟨269, true, (141011/1000000)⟩, ⟨126, true, (23763/200000)⟩, ⟨69, true, (24729/125000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 94, [96, 15, 32, 88, 72], ⟨578, true, (67787/500000)⟩⟩, ⟨.polynomial 16, [51, 81, 24, 85, 57], ⟨48, true, (30121/200000)⟩⟩, ⟨.polynomial 17, [94, 4, 30, 86, 57], ⟨248, true, (116131/1000000)⟩⟩, ⟨.polynomial 18, [48, 15, 98, 32, 69], ⟨129, true, (127389/1000000)⟩⟩, ⟨.polynomial 19, [24, 77, 32, 85, 59], ⟨279, true, (9557/62500)⟩⟩, ⟨.polynomial 78, [34, 78, 0, 7, 64], ⟨479, true, (94673/1000000)⟩⟩, ⟨.polynomial 111, [49, 33, 100, 25, 4, 95, 68], ⟨46, true, (59693/500000)⟩⟩, ⟨.polynomial 80, [18, 104, 29, 89, 102, 58, 51], ⟨18, true, (268083/1000000)⟩⟩]
def state84 : List Endpoint := [⟨18, true, (268083/1000000)⟩, ⟨46, true, (59693/500000)⟩, ⟨479, true, (94673/1000000)⟩, ⟨279, true, (9557/62500)⟩, ⟨129, true, (127389/1000000)⟩, ⟨248, true, (116131/1000000)⟩, ⟨48, true, (30121/200000)⟩, ⟨578, true, (67787/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 82, [5, 56, 10, 101, 37, 59, 67], ⟨346, true, (4133/31250)⟩⟩, ⟨.polynomial 27, [20, 102, 37, 91, 5, 60, 70], ⟨369, true, (17027/125000)⟩⟩, ⟨.polynomial 106, [18, 91, 86, 44, 105, 10, 56], ⟨59, true, (141387/1000000)⟩⟩, ⟨.polynomial 32, [41, 89, 19, 96, 37, 47, 68], ⟨47, true, (8877/50000)⟩⟩, ⟨.polynomial 108, [38, 6, 107, 97, 37, 90, 53], ⟨139, true, (108713/500000)⟩⟩, ⟨.polynomial 84, [10, 55, 15, 48, 41, 91, 76], ⟨178, true, (116317/1000000)⟩⟩, ⟨.polynomial 96, [40, 53, 1, 108, 109, 65, 82], ⟨168, true, (109561/500000)⟩⟩, ⟨.polynomial 85, [45, 57, 23, 96, 41, 89, 72], ⟨79, true, (159921/1000000)⟩⟩]
def state85 : List Endpoint := [⟨79, true, (159921/1000000)⟩, ⟨168, true, (109561/500000)⟩, ⟨178, true, (116317/1000000)⟩, ⟨139, true, (108713/500000)⟩, ⟨47, true, (8877/50000)⟩, ⟨59, true, (141387/1000000)⟩, ⟨369, true, (17027/125000)⟩, ⟨346, true, (4133/31250)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 35, [114, 9, 106], ⟨24, true, (152693/500000)⟩⟩, ⟨.polynomial 36, [27, 113, 105], ⟨25, true, (384477/1000000)⟩⟩, ⟨.polynomial 97, [115, 11, 9], ⟨34, true, (172321/500000)⟩⟩, ⟨.polynomial 39, [116, 28, 101], ⟨13, true, (352729/1000000)⟩⟩, ⟨.polynomial 98, [117, 27, 10], ⟨39, true, (53381/125000)⟩⟩, ⟨.polynomial 99, [53, 5, 94], ⟨89, true, (24353/50000)⟩⟩, ⟨.polynomial 43, [115, 28, 104], ⟨123, true, (60963/200000)⟩⟩, ⟨.polynomial 44, [116, 28, 13], ⟨239, true, (370227/1000000)⟩⟩]
def state86 : List Endpoint := [⟨239, true, (370227/1000000)⟩, ⟨123, true, (60963/200000)⟩, ⟨89, true, (24353/50000)⟩, ⟨39, true, (53381/125000)⟩, ⟨13, true, (352729/1000000)⟩, ⟨34, true, (172321/500000)⟩, ⟨25, true, (384477/1000000)⟩, ⟨24, true, (152693/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 47, [112, 19, 98], ⟨259, true, (10591/31250)⟩⟩, ⟨.polynomial 109, [31, 29, 10], ⟨128, true, (53991/125000)⟩⟩, ⟨.polynomial 48, [113, 30, 57], ⟨278, true, (92631/250000)⟩⟩, ⟨.polynomial 86, [112, 108, 21], ⟨349, true, (217929/500000)⟩⟩, ⟨.polynomial 50, [110, 80, 66], ⟨137, false, (117629/250000)⟩⟩, ⟨.polynomial 87, [107, 23, 71], ⟨149, true, (154953/500000)⟩⟩, ⟨.polynomial 54, [16, 72, 103], ⟨189, true, (6631/20000)⟩⟩, ⟨.polynomial 100, [41, 91], ⟨29, true, (129681/1000000)⟩⟩]
def state87 : List Endpoint := [⟨29, true, (129681/1000000)⟩, ⟨189, true, (6631/20000)⟩, ⟨149, true, (154953/500000)⟩, ⟨137, false, (117629/250000)⟩, ⟨349, true, (217929/500000)⟩, ⟨278, true, (92631/250000)⟩, ⟨128, true, (53991/125000)⟩, ⟨259, true, (10591/31250)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨29, true, (129681/1000000)⟩, ⟨189, true, (6631/20000)⟩, ⟨149, true, (154953/500000)⟩, ⟨137, false, (117629/250000)⟩, ⟨349, true, (217929/500000)⟩, ⟨278, true, (92631/250000)⟩, ⟨128, true, (53991/125000)⟩, ⟨259, true, (10591/31250)⟩, ⟨239, true, (370227/1000000)⟩, ⟨123, true, (60963/200000)⟩, ⟨89, true, (24353/50000)⟩, ⟨39, true, (53381/125000)⟩, ⟨13, true, (352729/1000000)⟩, ⟨34, true, (172321/500000)⟩, ⟨25, true, (384477/1000000)⟩, ⟨24, true, (152693/500000)⟩, ⟨79, true, (159921/1000000)⟩, ⟨168, true, (109561/500000)⟩, ⟨178, true, (116317/1000000)⟩, ⟨47, true, (8877/50000)⟩, ⟨59, true, (141387/1000000)⟩, ⟨369, true, (17027/125000)⟩, ⟨346, true, (4133/31250)⟩, ⟨18, true, (268083/1000000)⟩, ⟨46, true, (59693/500000)⟩, ⟨479, true, (94673/1000000)⟩, ⟨279, true, (9557/62500)⟩, ⟨129, true, (127389/1000000)⟩, ⟨248, true, (116131/1000000)⟩, ⟨48, true, (30121/200000)⟩, ⟨578, true, (67787/500000)⟩, ⟨357, true, (7959/50000)⟩, ⟨148, true, (35023/250000)⟩, ⟨356, true, (11179/62500)⟩, ⟨268, true, (93991/1000000)⟩, ⟨126, true, (23763/200000)⟩, ⟨15, true, (146701/1000000)⟩, ⟨389, true, (402649/1000000)⟩, ⟨247, true, (35009/100000)⟩, ⟨245, true, (17459/40000)⟩, ⟨56, true, (7141/20000)⟩, ⟨289, true, (707307/1000000)⟩, ⟨249, true, (707307/1000000)⟩, ⟨35, true, (357129/500000)⟩, ⟨67, true, (3421/20000)⟩, ⟨37, true, (51191/125000)⟩, ⟨457, true, (6473/50000)⟩, ⟨456, true, (10019/40000)⟩, ⟨478, true, (3283/31250)⟩, ⟨179, true, (122233/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨149, false, (251418291301/500000000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (154305212387/250000000000)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 40, 46, 50, 51, 56, 60, 61, 62, 65, 66, 68, 69, 72, 74, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 34, 91, 95, 19, 38, 48], ⟨467, true, (164319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [69, 34, 41, 95, 13, 37], ⟨16, true, (8347/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [70, 35, 42, 96, 13, 22], ⟨69, true, (39617/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [71, 34, 96, 48, 100, 17], ⟨27, true, (39731/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [71, 84, 2, 98, 72, 40], ⟨56, false, (7027/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [72, 85, 3, 99, 34, 87, 37], ⟨468, true, (108769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [73, 86, 4, 100, 22, 85, 55], ⟨679, true, (53741/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [72, 53, 100, 26, 99, 9, 81], ⟨179, true, (24447/200000)⟩⟩]
def state88 : List Endpoint := [⟨179, true, (24447/200000)⟩, ⟨679, true, (53741/500000)⟩, ⟨468, true, (108769/1000000)⟩, ⟨56, false, (7027/12500)⟩, ⟨27, true, (39731/200000)⟩, ⟨69, true, (39617/200000)⟩, ⟨16, true, (8347/50000)⟩, ⟨467, true, (164319/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [3, 81, 52, 101, 73, 32], ⟨47, false, (13811/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 82, 53, 102, 38, 87, 3], ⟨478, true, (52569/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 90, 45, 100, 52, 14, 12], ⟨469, true, (39403/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [74, 91, 46, 101, 52, 48, 12], ⟨689, true, (401853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [74, 59, 98, 99, 54, 19], ⟨269, true, (35253/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [74, 2, 0, 100, 41, 54], ⟨268, true, (11749/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 39, 40, 52, 103, 96, 51], ⟨378, true, (3391/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 3, 2, 1, 54, 93, 92], ⟨456, true, (250913/1000000)⟩⟩]
def state89 : List Endpoint := [⟨456, true, (250913/1000000)⟩, ⟨378, true, (3391/15625)⟩, ⟨268, true, (11749/125000)⟩, ⟨269, true, (35253/250000)⟩, ⟨689, true, (401853/1000000)⟩, ⟨469, true, (39403/100000)⟩, ⟨478, true, (52569/500000)⟩, ⟨47, false, (13811/31250)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [73, 87, 42, 21, 55, 94, 93], ⟨457, true, (25909/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [71, 88, 96, 2, 26, 23, 44], ⟨127, true, (195789/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [72, 89, 97, 3, 26, 59], ⟨279, true, (76461/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [72, 94, 95, 2, 32, 62, 31], ⟨37, true, (204911/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 95, 96, 3, 44, 60, 18], ⟨67, true, (171393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [74, 96, 97, 4, 43, 54, 101], ⟨367, true, (114411/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [74, 14, 47, 98, 51, 45, 32], ⟨78, true, (234951/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [75, 15, 48, 99, 17, 40, 11], ⟨678, true, (22969/125000)⟩⟩]
def state90 : List Endpoint := [⟨678, true, (22969/125000)⟩, ⟨78, true, (234951/1000000)⟩, ⟨367, true, (114411/1000000)⟩, ⟨67, true, (171393/1000000)⟩, ⟨37, true, (204911/500000)⟩, ⟨279, true, (76461/500000)⟩, ⟨127, true, (195789/1000000)⟩, ⟨457, true, (25909/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨678, true, (22969/125000)⟩, ⟨78, true, (234951/1000000)⟩, ⟨367, true, (114411/1000000)⟩, ⟨67, true, (171393/1000000)⟩, ⟨37, true, (204911/500000)⟩, ⟨279, true, (76461/500000)⟩, ⟨127, true, (195789/1000000)⟩, ⟨457, true, (25909/200000)⟩, ⟨456, true, (250913/1000000)⟩, ⟨378, true, (3391/15625)⟩, ⟨269, true, (35253/250000)⟩, ⟨689, true, (401853/1000000)⟩, ⟨478, true, (52569/500000)⟩, ⟨47, false, (13811/31250)⟩, ⟨179, true, (24447/200000)⟩, ⟨679, true, (53741/500000)⟩, ⟨468, true, (108769/1000000)⟩, ⟨27, true, (39731/200000)⟩, ⟨69, true, (39617/200000)⟩, ⟨16, true, (8347/50000)⟩, ⟨467, true, (164319/1000000)⟩, ⟨29, true, (129681/1000000)⟩, ⟨137, false, (117629/250000)⟩, ⟨24, true, (152693/500000)⟩, ⟨178, true, (116317/1000000)⟩, ⟨59, true, (141387/1000000)⟩, ⟨369, true, (17027/125000)⟩, ⟨479, true, (94673/1000000)⟩, ⟨248, true, (116131/1000000)⟩, ⟨578, true, (67787/500000)⟩, ⟨356, true, (11179/62500)⟩, ⟨15, true, (146701/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨358, false, (47843748671/100000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨258, false, (161411465527/200000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (496371783543/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 39, 42, 44, 45, 49, 52, 54, 57, 60, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 0, [2, 53], ⟨35, true, (714261/1000000)⟩⟩, ⟨.polynomial 60, [65, 16], ⟨249, true, (176833/250000)⟩⟩, ⟨.polynomial 61, [66, 17], ⟨289, true, (176833/250000)⟩⟩, ⟨.polynomial 62, [20, 76, 68], ⟨25, true, (76931/200000)⟩⟩, ⟨.polynomial 63, [78, 23, 64], ⟨13, true, (17647/50000)⟩⟩, ⟨.polynomial 102, [79, 23, 31], ⟨39, true, (427301/1000000)⟩⟩, ⟨.polynomial 65, [79, 9, 59], ⟨56, true, (357393/1000000)⟩⟩, ⟨.polynomial 91, [80, 8, 36], ⟨58, true, (18541/40000)⟩⟩]
def state91 : List Endpoint := [⟨58, true, (18541/40000)⟩, ⟨56, true, (357393/1000000)⟩, ⟨39, true, (427301/1000000)⟩, ⟨13, true, (17647/50000)⟩, ⟨25, true, (76931/200000)⟩, ⟨289, true, (176833/250000)⟩, ⟨249, true, (176833/250000)⟩, ⟨35, true, (714261/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 103, [78, 72, 10], ⟨237, true, (300411/1000000)⟩⟩, ⟨.polynomial 66, [79, 19, 35], ⟨239, true, (92557/250000)⟩⟩, ⟨.polynomial 1, [77, 76, 18], ⟨245, true, (436913/1000000)⟩⟩, ⟨.polynomial 67, [78, 75, 31], ⟨247, true, (350319/1000000)⟩⟩, ⟨.polynomial 68, [77, 18, 67], ⟨125, true, (381789/1000000)⟩⟩, ⟨.polynomial 69, [78, 18, 65], ⟨259, true, (169461/500000)⟩⟩, ⟨.polynomial 2, [23, 73, 65], ⟨389, true, (25189/62500)⟩⟩, ⟨.polynomial 72, [71, 42, 29], ⟨149, true, (77477/250000)⟩⟩]
def state92 : List Endpoint := [⟨149, true, (77477/250000)⟩, ⟨389, true, (25189/62500)⟩, ⟨259, true, (169461/500000)⟩, ⟨125, true, (381789/1000000)⟩, ⟨247, true, (350319/1000000)⟩, ⟨245, true, (436913/1000000)⟩, ⟨239, true, (92557/250000)⟩, ⟨237, true, (300411/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 74, [40, 30, 67], ⟨189, true, (10361/31250)⟩⟩, ⟨.polynomial 110, [93, 90, 13, 21, 65], ⟨27, true, (99439/500000)⟩⟩, ⟨.polynomial 75, [13, 11, 92, 49, 66], ⟨16, true, (6687/40000)⟩⟩, ⟨.polynomial 3, [18, 91, 14, 44, 65], ⟨15, true, (146909/1000000)⟩⟩, ⟨.polynomial 112, [43, 86, 16, 87, 63], ⟨26, true, (18601/200000)⟩⟩, ⟨.polynomial 5, [89, 87, 88, 8, 64], ⟨126, true, (59429/500000)⟩⟩, ⟨.polynomial 6, [89, 8, 20, 88, 65], ⟨269, true, (17627/125000)⟩⟩, ⟨.polynomial 76, [90, 20, 51, 0, 65], ⟨268, true, (18799/200000)⟩⟩]
def state93 : List Endpoint := [⟨268, true, (18799/200000)⟩, ⟨269, true, (17627/125000)⟩, ⟨126, true, (59429/500000)⟩, ⟨26, true, (18601/200000)⟩, ⟨15, true, (146909/1000000)⟩, ⟨16, true, (6687/40000)⟩, ⟨27, true, (99439/500000)⟩, ⟨189, true, (10361/31250)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 12, [52, 81, 22, 82, 67], ⟨489, true, (27747/250000)⟩⟩, ⟨.polynomial 105, [29, 90, 98, 16, 75], ⟨357, true, (79623/500000)⟩⟩, ⟨.polynomial 16, [58, 84, 18, 88, 62], ⟨48, true, (150843/1000000)⟩⟩, ⟨.polynomial 17, [96, 2, 24, 89, 62], ⟨248, true, (23227/200000)⟩⟩, ⟨.polynomial 18, [49, 12, 100, 26, 72], ⟨129, true, (63777/500000)⟩⟩, ⟨.polynomial 19, [19, 80, 26, 88, 64], ⟨279, true, (76463/500000)⟩⟩, ⟨.polynomial 78, [28, 81, 0, 5, 68], ⟨479, true, (47339/500000)⟩⟩, ⟨.polynomial 111, [47, 27, 102, 20, 4, 97, 72], ⟨46, true, (11957/100000)⟩⟩]
def state94 : List Endpoint := [⟨46, true, (11957/100000)⟩, ⟨479, true, (47339/500000)⟩, ⟨279, true, (76463/500000)⟩, ⟨129, true, (63777/500000)⟩, ⟨248, true, (23227/200000)⟩, ⟨48, true, (150843/1000000)⟩, ⟨357, true, (79623/500000)⟩, ⟨489, true, (27747/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 82, [4, 58, 7, 102, 30, 65, 70], ⟨346, true, (33067/250000)⟩⟩, ⟨.polynomial 27, [16, 103, 30, 93, 4, 66, 73], ⟨369, true, (34063/250000)⟩⟩, ⟨.polynomial 106, [14, 93, 88, 38, 106, 8, 56], ⟨59, true, (35379/250000)⟩⟩, ⟨.polynomial 32, [34, 91, 15, 98, 30, 42, 72], ⟨47, true, (44433/250000)⟩⟩, ⟨.polynomial 108, [31, 5, 108, 99, 30, 92, 49], ⟨139, true, (27219/125000)⟩⟩, ⟨.polynomial 84, [9, 51, 12, 43, 34, 93, 79], ⟨178, true, (58181/500000)⟩⟩, ⟨.polynomial 96, [33, 49, 1, 109, 110, 71, 84], ⟨168, true, (219547/1000000)⟩⟩, ⟨.polynomial 85, [38, 53, 19, 98, 34, 91, 76], ⟨79, true, (80007/500000)⟩⟩]
def state95 : List Endpoint := [⟨79, true, (80007/500000)⟩, ⟨168, true, (219547/1000000)⟩, ⟨178, true, (58181/500000)⟩, ⟨139, true, (27219/125000)⟩, ⟨47, true, (44433/250000)⟩, ⟨59, true, (35379/250000)⟩, ⟨369, true, (34063/250000)⟩, ⟨346, true, (33067/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨79, true, (80007/500000)⟩, ⟨168, true, (219547/1000000)⟩, ⟨178, true, (58181/500000)⟩, ⟨47, true, (44433/250000)⟩, ⟨59, true, (35379/250000)⟩, ⟨369, true, (34063/250000)⟩, ⟨346, true, (33067/250000)⟩, ⟨46, true, (11957/100000)⟩, ⟨479, true, (47339/500000)⟩, ⟨279, true, (76463/500000)⟩, ⟨129, true, (63777/500000)⟩, ⟨248, true, (23227/200000)⟩, ⟨268, true, (18799/200000)⟩, ⟨269, true, (17627/125000)⟩, ⟨126, true, (59429/500000)⟩, ⟨26, true, (18601/200000)⟩, ⟨15, true, (146909/1000000)⟩, ⟨16, true, (6687/40000)⟩, ⟨27, true, (99439/500000)⟩, ⟨389, true, (25189/62500)⟩, ⟨247, true, (350319/1000000)⟩, ⟨245, true, (436913/1000000)⟩, ⟨56, true, (357393/1000000)⟩, ⟨289, true, (176833/250000)⟩, ⟨249, true, (176833/250000)⟩, ⟨35, true, (714261/1000000)⟩, ⟨678, true, (22969/125000)⟩, ⟨457, true, (25909/200000)⟩, ⟨456, true, (250913/1000000)⟩, ⟨478, true, (52569/500000)⟩, ⟨179, true, (24447/200000)⟩, ⟨356, true, (11179/62500)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨145, false, (67930383961/125000000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨279, false, (709179/2000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨28, false, (249739295849/500000000000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 25, 28, 29, 33, 37, 38, 39, 40, 47, 48, 52, 54, 70, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 97, [71, 7, 6], ⟨34, true, (172419/500000)⟩⟩, ⟨.polynomial 39, [72, 18, 59], ⟨13, true, (14127/40000)⟩⟩, ⟨.polynomial 43, [69, 16, 60], ⟨123, true, (152429/500000)⟩⟩, ⟨.polynomial 44, [70, 16, 8], ⟨239, true, (92567/250000)⟩⟩, ⟨.polynomial 47, [66, 13, 54], ⟨259, true, (169463/500000)⟩⟩, ⟨.polynomial 109, [19, 17, 6], ⟨128, true, (1081/2500)⟩⟩, ⟨.polynomial 48, [67, 18, 32], ⟨278, true, (370747/1000000)⟩⟩, ⟨.polynomial 87, [61, 15, 37], ⟨149, true, (309913/1000000)⟩⟩]
def state96 : List Endpoint := [⟨149, true, (309913/1000000)⟩, ⟨278, true, (370747/1000000)⟩, ⟨128, true, (1081/2500)⟩, ⟨259, true, (169463/500000)⟩, ⟨239, true, (92567/250000)⟩, ⟨123, true, (152429/500000)⟩, ⟨13, true, (14127/40000)⟩, ⟨34, true, (172419/500000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 100, [26, 46], ⟨29, true, (129943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 21, 77, 24, 12, 29, 38], ⟨467, true, (3289/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [56, 41, 32, 81, 8, 26], ⟨16, true, (167299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [56, 69, 0, 82, 11, 68, 41], ⟨679, true, (107497/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [55, 39, 82, 15, 81, 4, 64], ⟨179, true, (30559/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [54, 41, 76, 77, 37, 8], ⟨269, true, (141017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 22, 23, 34, 80, 74, 33], ⟨378, true, (43451/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [52, 64, 24, 8, 36, 71, 70], ⟨457, true, (16199/125000)⟩⟩]
def state97 : List Endpoint := [⟨457, true, (16199/125000)⟩, ⟨378, true, (43451/200000)⟩, ⟨269, true, (141017/1000000)⟩, ⟨179, true, (30559/250000)⟩, ⟨679, true, (107497/1000000)⟩, ⟨16, true, (167299/1000000)⟩, ⟨467, true, (3289/20000)⟩, ⟨29, true, (129943/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [51, 65, 73, 1, 13, 10, 26], ⟨127, true, (9799/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [52, 66, 74, 2, 13, 40], ⟨279, true, (152931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 71, 72, 2, 17, 43, 16], ⟨37, true, (82009/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 72, 73, 3, 26, 41, 8], ⟨67, true, (3433/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 73, 74, 4, 26, 51, 78], ⟨367, true, (114413/1000000)⟩⟩, ⟨.polynomial 0, [0, 72], ⟨35, true, (714263/1000000)⟩⟩, ⟨.polynomial 60, [83, 10], ⟨249, true, (707347/1000000)⟩⟩, ⟨.polynomial 61, [84, 11], ⟨289, true, (707347/1000000)⟩⟩]
def state98 : List Endpoint := [⟨289, true, (707347/1000000)⟩, ⟨249, true, (707347/1000000)⟩, ⟨35, true, (714263/1000000)⟩, ⟨367, true, (114413/1000000)⟩, ⟨67, true, (3433/20000)⟩, ⟨37, true, (82009/200000)⟩, ⟨279, true, (152931/1000000)⟩, ⟨127, true, (9799/50000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨289, true, (707347/1000000)⟩, ⟨249, true, (707347/1000000)⟩, ⟨35, true, (714263/1000000)⟩, ⟨367, true, (114413/1000000)⟩, ⟨67, true, (3433/20000)⟩, ⟨37, true, (82009/200000)⟩, ⟨279, true, (152931/1000000)⟩, ⟨127, true, (9799/50000)⟩, ⟨457, true, (16199/125000)⟩, ⟨378, true, (43451/200000)⟩, ⟨269, true, (141017/1000000)⟩, ⟨179, true, (30559/250000)⟩, ⟨16, true, (167299/1000000)⟩, ⟨467, true, (3289/20000)⟩, ⟨29, true, (129943/1000000)⟩, ⟨178, true, (58181/500000)⟩, ⟨59, true, (35379/250000)⟩, ⟨369, true, (34063/250000)⟩, ⟨479, true, (47339/500000)⟩, ⟨248, true, (23227/200000)⟩, ⟨15, true, (146909/1000000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨368, true, (126489/1000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨135, false, (104517/125000)⟩, ⟨289, false, (874061/1000000)⟩, ⟨128, false, (413754886477/500000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (8307878843/10000000000)⟩, ⟨39, false, (395915753273/500000000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨27, false, (829550840151/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (118313160047/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (250032154261/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 26, 28, 29, 32, 35, 40, 56, 57, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 63, [56, 12, 43], ⟨13, true, (353299/1000000)⟩⟩, ⟨.polynomial 65, [56, 5, 37], ⟨56, true, (7153/20000)⟩⟩, ⟨.polynomial 103, [54, 48, 5], ⟨237, true, (300413/1000000)⟩⟩, ⟨.polynomial 66, [55, 13, 20], ⟨239, true, (370269/1000000)⟩⟩, ⟨.polynomial 67, [53, 50, 17], ⟨247, true, (7009/20000)⟩⟩, ⟨.polynomial 68, [52, 12, 43], ⟨125, true, (19099/50000)⟩⟩, ⟨.polynomial 69, [53, 12, 41], ⟨259, true, (338931/1000000)⟩⟩, ⟨.polynomial 2, [16, 49, 41], ⟨389, true, (80651/200000)⟩⟩]
def state99 : List Endpoint := [⟨389, true, (80651/200000)⟩, ⟨259, true, (338931/1000000)⟩, ⟨125, true, (19099/50000)⟩, ⟨247, true, (7009/20000)⟩, ⟨239, true, (370269/1000000)⟩, ⟨237, true, (300413/1000000)⟩, ⟨56, true, (7153/20000)⟩, ⟨13, true, (353299/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 71, [16, 47, 46], ⟨145, true, (39449/125000)⟩⟩, ⟨.polynomial 72, [48, 27, 20], ⟨149, true, (154957/500000)⟩⟩, ⟨.polynomial 74, [25, 21, 44], ⟨189, true, (165799/500000)⟩⟩, ⟨.polynomial 75, [10, 9, 67, 31, 43], ⟨16, true, (8373/50000)⟩⟩, ⟨.polynomial 3, [14, 66, 11, 28, 42], ⟨15, true, (147031/1000000)⟩⟩, ⟨.polynomial 5, [63, 61, 62, 7, 41], ⟨126, true, (29721/250000)⟩⟩, ⟨.polynomial 6, [63, 7, 15, 62, 42], ⟨269, true, (7051/50000)⟩⟩, ⟨.polynomial 9, [17, 58, 71, 59, 46], ⟨356, true, (35773/200000)⟩⟩]
def state100 : List Endpoint := [⟨356, true, (35773/200000)⟩, ⟨269, true, (7051/50000)⟩, ⟨126, true, (29721/250000)⟩, ⟨15, true, (147031/1000000)⟩, ⟨16, true, (8373/50000)⟩, ⟨189, true, (165799/500000)⟩, ⟨149, true, (154957/500000)⟩, ⟨145, true, (39449/125000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 12, [35, 56, 17, 57, 44], ⟨489, true, (110991/1000000)⟩⟩, ⟨.polynomial 105, [22, 64, 72, 14, 50], ⟨357, true, (159297/1000000)⟩⟩, ⟨.polynomial 18, [32, 8, 72, 19, 47], ⟨129, true, (25531/200000)⟩⟩, ⟨.polynomial 19, [15, 53, 19, 61, 42], ⟨279, true, (76467/500000)⟩⟩, ⟨.polynomial 78, [21, 54, 0, 3, 45], ⟨479, true, (94681/1000000)⟩⟩, ⟨.polynomial 27, [10, 73, 21, 64, 2, 43, 47], ⟨369, true, (68137/500000)⟩⟩, ⟨.polynomial 85, [24, 33, 9, 64, 21, 57, 46], ⟨79, true, (40017/250000)⟩⟩, ⟨.polynomial 39, [79, 11, 66], ⟨13, true, (17673/50000)⟩⟩]
def state101 : List Endpoint := [⟨13, true, (17673/50000)⟩, ⟨79, true, (40017/250000)⟩, ⟨369, true, (68137/500000)⟩, ⟨479, true, (94681/1000000)⟩, ⟨279, true, (76467/500000)⟩, ⟨129, true, (25531/200000)⟩, ⟨357, true, (159297/1000000)⟩, ⟨489, true, (110991/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨13, true, (17673/50000)⟩, ⟨79, true, (40017/250000)⟩, ⟨369, true, (68137/500000)⟩, ⟨479, true, (94681/1000000)⟩, ⟨279, true, (76467/500000)⟩, ⟨357, true, (159297/1000000)⟩, ⟨356, true, (35773/200000)⟩, ⟨269, true, (7051/50000)⟩, ⟨126, true, (29721/250000)⟩, ⟨15, true, (147031/1000000)⟩, ⟨145, true, (39449/125000)⟩, ⟨389, true, (80651/200000)⟩, ⟨247, true, (7009/20000)⟩, ⟨56, true, (7153/20000)⟩, ⟨289, true, (707347/1000000)⟩, ⟨35, true, (714263/1000000)⟩, ⟨179, true, (30559/250000)⟩, ⟨38, true, (312489/1000000)⟩, ⟨389, false, (32765159353/50000000000)⟩, ⟨249, false, (874061/1000000)⟩, ⟨13, false, (77180265099/125000000000)⟩, ⟨35, false, (104517/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 15, 16, 19, 22, 24, 26, 35, 45, 47, 51, 55, 56, 58, 59, 61, 62, 63, 66, 67, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 42, [34, 32, 6], ⟨235, true, (72973/200000)⟩⟩, ⟨.polynomial 43, [35, 9, 29], ⟨123, true, (76221/250000)⟩⟩, ⟨.polynomial 44, [36, 9, 4], ⟨239, true, (185147/500000)⟩⟩, ⟨.polynomial 47, [34, 7, 26], ⟨259, true, (169467/500000)⟩⟩, ⟨.polynomial 49, [9, 31, 27], ⟨359, true, (345297/1000000)⟩⟩, ⟨.polynomial 87, [31, 8, 21], ⟨149, true, (309917/1000000)⟩⟩, ⟨.polynomial 113, [16], ⟨134, false, (85551/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [28, 13, 20, 45, 7, 16], ⟨16, true, (167543/1000000)⟩⟩]
def state102 : List Endpoint := [⟨16, true, (167543/1000000)⟩, ⟨134, false, (85551/125000)⟩, ⟨149, true, (309917/1000000)⟩, ⟨359, true, (345297/1000000)⟩, ⟨259, true, (169467/500000)⟩, ⟨239, true, (185147/500000)⟩, ⟨123, true, (76221/250000)⟩, ⟨235, true, (72973/200000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [28, 36, 0, 46, 9, 35, 24], ⟨679, true, (21501/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [28, 12, 13, 21, 42, 38, 20], ⟨378, true, (43479/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [28, 32, 37, 0, 7, 24], ⟨279, true, (152937/1000000)⟩⟩]
def state103 : List Endpoint := [⟨279, true, (152937/1000000)⟩, ⟨378, true, (43479/200000)⟩, ⟨679, true, (21501/200000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-312489/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-714263/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-17673/50000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-72973/200000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-185147/500000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-707347/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-169467/500000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((85551/125000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-345297/1000000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-309917/1000000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-152937/1000000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-21501/200000),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation33
def factor33 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor34 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
def factor36 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-76221/250000),[])]
def factor37 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-7051/50000),[])]
def factor38 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-7153/20000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (0,2,6,5) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (-1,[4, 7]), (1,[0, 4]), (1,[6]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨38, true, (312489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((312489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (714263/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((714263/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (17673/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((17673/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (72973/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((72973/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (185147/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((185147/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (707347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((707347/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (169467/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((169467/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (85551/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((85551/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (345297/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((345297/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (309917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((309917/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (152937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((152937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (21501/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((21501/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨123, true, (76221/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((76221/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (7051/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((7051/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (7153/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((7153/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((134957/1000000),(393987/1000000)), ((27561/200000),(455169/1000000)), ((156253/250000),(205651/250000)), ((479727/1000000),(75597/100000)), ((479727/1000000),(205651/250000)), ((142109/250000),(404911/500000)), ((286861/1000000),(22091/40000)), ((157219/1000000),(366931/1000000)), ((328057/1000000),(961057/2000000)), ((154273/250000),(809659/1000000)), ((861277/1000000),1), ((5793/25000),(507963/1000000)), ((27561/200000),(14381/40000)), ((844069/1000000),1)]

def box0 : Box := [((130949/1000000),(223177/500000)), ((125993/1000000),(232921/500000)), ((152183/250000),(104517/125000)), ((436937/1000000),(192931/250000)), ((227047/500000),(104517/125000)), ((55667/100000),(217271/250000)), ((267881/1000000),(117901/200000)), ((9351/62500),(209173/500000)), ((67921/250000),(961057/2000000)), ((566371/1000000),(434859/500000)), ((831971/1000000),1), ((10581/50000),(53897/100000)), ((125993/1000000),(248497/500000)), ((4039/5000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(130949/1000000)⟩, ⟨1,1,true,(125993/1000000)⟩, ⟨2,11,true,(10581/50000)⟩, ⟨3,2,true,(152183/250000)⟩, ⟨4,0,false,(223177/500000)⟩, ⟨5,12,true,(125993/1000000)⟩, ⟨6,1,false,(471271/1000000)⟩, ⟨7,1,false,(232921/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((130949/1000000),(223177/500000)), ((125993/1000000),(232921/500000)), ((152183/250000),(20849/25000)), ((112327/250000),(766513/1000000)), ((464711/1000000),(104517/125000)), ((55667/100000),(217271/250000)), ((267881/1000000),(117901/200000)), ((9351/62500),(209173/500000)), ((67921/250000),(961057/2000000)), ((566371/1000000),(434859/500000)), ((836533/1000000),1), ((10581/50000),(133509/250000)), ((125993/1000000),(248497/500000)), ((161863/200000),1)]
def cutGroup1 : List Cut := [⟨8,10,true,(41667/50000)⟩, ⟨8,13,true,(161863/200000)⟩, ⟨9,4,true,(464711/1000000)⟩, ⟨10,2,false,(20849/25000)⟩, ⟨10,3,true,(112327/250000)⟩, ⟨10,10,true,(836533/1000000)⟩, ⟨10,11,false,(133509/250000)⟩, ⟨11,3,false,(766513/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((130949/1000000),(223177/500000)), ((125993/1000000),(232921/500000)), ((152183/250000),(20849/25000)), ((112327/250000),(766513/1000000)), ((464711/1000000),(104517/125000)), ((55667/100000),(869041/1000000)), ((267881/1000000),(58337/100000)), ((9351/62500),(209173/500000)), ((27893/100000),(961057/2000000)), ((566371/1000000),(416539/500000)), ((836533/1000000),1), ((10581/50000),(133509/250000)), ((125993/1000000),(481941/1000000)), ((813889/1000000),1)]
def cutGroup2 : List Cut := [⟨12,12,false,(490839/1000000)⟩, ⟨13,13,true,(813889/1000000)⟩, ⟨14,5,false,(869041/1000000)⟩, ⟨15,6,false,(58337/100000)⟩, ⟨16,9,false,(869041/1000000)⟩, ⟨17,9,false,(416539/500000)⟩, ⟨18,8,true,(27893/100000)⟩, ⟨18,12,false,(481941/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((130949/1000000),(223177/500000)), ((125993/1000000),(232921/500000)), ((152183/250000),(20849/25000)), ((112327/250000),(766513/1000000)), ((464711/1000000),(104517/125000)), ((55667/100000),(869041/1000000)), ((270093/1000000),(58337/100000)), ((150863/1000000),(202253/500000)), ((29533/100000),(961057/2000000)), ((598079/1000000),(51841/62500)), ((836533/1000000),1), ((10581/50000),(133509/250000)), ((125993/1000000),(1172/3125)), ((813889/1000000),1)]
def cutGroup3 : List Cut := [⟨19,12,false,(443829/1000000)⟩, ⟨20,9,true,(598079/1000000)⟩, ⟨21,8,true,(29533/100000)⟩, ⟨21,9,false,(51841/62500)⟩, ⟨22,7,true,(150863/1000000)⟩, ⟨23,7,false,(202253/500000)⟩, ⟨24,6,true,(270093/1000000)⟩, ⟨25,12,false,(1172/3125)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((65681/500000),(223177/500000)), ((126189/1000000),(232921/500000)), ((152183/250000),(832401/1000000)), ((112327/250000),(766513/1000000)), ((464711/1000000),(832401/1000000)), ((55667/100000),(868349/1000000)), ((270093/1000000),(58337/100000)), ((150863/1000000),(202253/500000)), ((29533/100000),(961057/2000000)), ((598079/1000000),(51841/62500)), ((836533/1000000),1), ((10581/50000),(21153/40000)), ((126189/1000000),(1172/3125)), ((813889/1000000),1)]
def cutGroup4 : List Cut := [⟨26,4,false,(20849/25000)⟩, ⟨27,0,true,(65681/500000)⟩, ⟨28,2,false,(832401/1000000)⟩, ⟨28,11,false,(21153/40000)⟩, ⟨29,4,false,(832401/1000000)⟩, ⟨30,5,false,(868349/1000000)⟩, ⟨31,12,true,(126189/1000000)⟩, ⟨32,1,true,(126189/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((16461/125000),(221861/500000)), ((25249/200000),(462107/1000000)), ((619019/1000000),(832401/1000000)), ((112327/250000),(766513/1000000)), ((464711/1000000),(832401/1000000)), ((559317/1000000),(868349/1000000)), ((270093/1000000),(58337/100000)), ((150863/1000000),(202253/500000)), ((29533/100000),(961057/2000000)), ((598079/1000000),(51841/62500)), ((836533/1000000),1), ((113223/500000),(21153/40000)), ((25249/200000),(1172/3125)), ((813889/1000000),1)]
def cutGroup5 : List Cut := [⟨33,5,true,(559317/1000000)⟩, ⟨0,0,true,(16461/125000)⟩, ⟨1,1,true,(25249/200000)⟩, ⟨2,11,true,(113223/500000)⟩, ⟨3,2,true,(619019/1000000)⟩, ⟨4,0,false,(221861/500000)⟩, ⟨5,12,true,(25249/200000)⟩, ⟨7,1,false,(462107/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((16461/125000),(221861/500000)), ((25249/200000),(462107/1000000)), ((619019/1000000),(4139/5000)), ((58819/125000),(761397/1000000)), ((465179/1000000),(832401/1000000)), ((559317/1000000),(32873/40000)), ((270093/1000000),(58337/100000)), ((150863/1000000),(202253/500000)), ((29533/100000),(961057/2000000)), ((598079/1000000),(51841/62500)), ((426449/500000),1), ((113223/500000),(522407/1000000)), ((25249/200000),(1172/3125)), ((835943/1000000),1)]
def cutGroup6 : List Cut := [⟨9,4,true,(465179/1000000)⟩, ⟨10,2,false,(4139/5000)⟩, ⟨10,3,true,(58819/125000)⟩, ⟨10,10,true,(426449/500000)⟩, ⟨10,11,false,(522407/1000000)⟩, ⟨11,3,false,(761397/1000000)⟩, ⟨13,5,false,(32873/40000)⟩, ⟨13,13,true,(835943/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((16461/125000),(221861/500000)), ((25249/200000),(462107/1000000)), ((619019/1000000),(4139/5000)), ((58819/125000),(761397/1000000)), ((465179/1000000),(832401/1000000)), ((559317/1000000),(32873/40000)), ((135861/500000),(281339/500000)), ((77261/500000),(394997/1000000)), ((305947/1000000),(961057/2000000)), ((304831/500000),(814619/1000000)), ((426449/500000),1), ((113223/500000),(522407/1000000)), ((25249/200000),(18137/50000)), ((835943/1000000),1)]
def cutGroup7 : List Cut := [⟨15,6,false,(281339/500000)⟩, ⟨17,9,false,(814619/1000000)⟩, ⟨34,6,true,(135861/500000)⟩, ⟨20,9,true,(304831/500000)⟩, ⟨21,8,true,(305947/1000000)⟩, ⟨22,7,true,(77261/500000)⟩, ⟨23,7,false,(394997/1000000)⟩, ⟨25,12,false,(18137/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((66281/500000),(221861/500000)), ((67463/500000),(462107/1000000)), ((619019/1000000),(826153/1000000)), ((58819/125000),(761397/1000000)), ((58819/125000),(826153/1000000)), ((559317/1000000),(32873/40000)), ((135861/500000),(281339/500000)), ((77261/500000),(394997/1000000)), ((305947/1000000),(961057/2000000)), ((304831/500000),(814619/1000000)), ((426449/500000),1), ((113223/500000),(517291/1000000)), ((67463/500000),(18137/50000)), ((835943/1000000),1)]
def cutGroup8 : List Cut := [⟨26,4,false,(4139/5000)⟩, ⟨27,0,true,(66281/500000)⟩, ⟨28,2,false,(826153/1000000)⟩, ⟨28,11,false,(517291/1000000)⟩, ⟨29,4,false,(826153/1000000)⟩, ⟨31,12,true,(67463/500000)⟩, ⟨32,1,true,(67463/500000)⟩, ⟨35,4,true,(58819/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((134543/1000000),(393987/1000000)), ((27063/200000),(57661/125000)), ((156253/250000),(826153/1000000)), ((58819/125000),(761397/1000000)), ((58819/125000),(826153/1000000)), ((141283/250000),(32873/40000)), ((135861/500000),(281339/500000)), ((77261/500000),(394997/1000000)), ((305947/1000000),(961057/2000000)), ((304831/500000),(814619/1000000)), ((426449/500000),1), ((5793/25000),(517291/1000000)), ((27063/200000),(18137/50000)), ((835943/1000000),1)]
def cutGroup9 : List Cut := [⟨33,5,true,(141283/250000)⟩, ⟨0,0,true,(134543/1000000)⟩, ⟨1,1,true,(27063/200000)⟩, ⟨2,11,true,(5793/25000)⟩, ⟨3,2,true,(156253/250000)⟩, ⟨4,0,false,(393987/1000000)⟩, ⟨5,12,true,(27063/200000)⟩, ⟨6,1,false,(57661/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((134543/1000000),(393987/1000000)), ((27063/200000),(455169/1000000)), ((156253/250000),(412211/500000)), ((479727/1000000),(75597/100000)), ((474249/1000000),(826153/1000000)), ((141283/250000),(32873/40000)), ((135861/500000),(281339/500000)), ((77261/500000),(394997/1000000)), ((305947/1000000),(961057/2000000)), ((304831/500000),(814619/1000000)), ((861277/1000000),1), ((5793/25000),(51339/100000)), ((27063/200000),(18137/50000)), ((835943/1000000),1)]
def cutGroup10 : List Cut := [⟨7,1,false,(455859/1000000)⟩, ⟨36,1,false,(455169/1000000)⟩, ⟨9,4,true,(474249/1000000)⟩, ⟨10,2,false,(412211/500000)⟩, ⟨10,3,true,(479727/1000000)⟩, ⟨10,10,true,(861277/1000000)⟩, ⟨10,11,false,(51339/100000)⟩, ⟨11,3,false,(75597/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((134543/1000000),(393987/1000000)), ((27063/200000),(455169/1000000)), ((156253/250000),(412211/500000)), ((479727/1000000),(75597/100000)), ((474249/1000000),(826153/1000000)), ((141283/250000),(404911/500000)), ((141371/500000),(22091/40000)), ((77261/500000),(1553/4000)), ((305947/1000000),(961057/2000000)), ((154273/250000),(809659/1000000)), ((861277/1000000),1), ((5793/25000),(51339/100000)), ((27063/200000),(18137/50000)), ((844069/1000000),1)]
def cutGroup11 : List Cut := [⟨13,5,false,(404911/500000)⟩, ⟨13,13,true,(844069/1000000)⟩, ⟨15,6,false,(22091/40000)⟩, ⟨37,6,true,(55267/200000)⟩, ⟨17,9,false,(809659/1000000)⟩, ⟨34,6,true,(141371/500000)⟩, ⟨20,9,true,(154273/250000)⟩, ⟨38,7,false,(1553/4000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((134957/1000000),(393987/1000000)), ((27063/200000),(455169/1000000)), ((156253/250000),(205651/250000)), ((479727/1000000),(75597/100000)), ((474249/1000000),(412211/500000)), ((141283/250000),(404911/500000)), ((141371/500000),(22091/40000)), ((157219/1000000),(366931/1000000)), ((328057/1000000),(961057/2000000)), ((154273/250000),(809659/1000000)), ((861277/1000000),1), ((5793/25000),(507963/1000000)), ((27063/200000),(14381/40000)), ((844069/1000000),1)]
def cutGroup12 : List Cut := [⟨21,8,true,(328057/1000000)⟩, ⟨22,7,true,(157219/1000000)⟩, ⟨23,7,false,(366931/1000000)⟩, ⟨25,12,false,(14381/40000)⟩, ⟨26,4,false,(412211/500000)⟩, ⟨27,0,true,(134957/1000000)⟩, ⟨28,2,false,(205651/250000)⟩, ⟨28,11,false,(507963/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨29,4,false,(205651/250000)⟩, ⟨31,12,true,(27561/200000)⟩, ⟨32,1,true,(27561/200000)⟩, ⟨35,4,true,(479727/1000000)⟩, ⟨33,5,true,(142109/250000)⟩, ⟨39,6,true,(286861/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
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
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  exact coordinate_bounds p hbox hs hstate103


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-268693495519/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-98323703969/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-60008062541/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-137386488769/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((4971540583/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-54592990529/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-44485763621/250000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-19017944819/80000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-6100529481/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4707360801/20000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-15749454761/100000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-7200883213/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((2481641403/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-45697846553/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((684799/1000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (5526218199/10000000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨139, false, (139843306389/250000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨349, false, (74330187579/100000000000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨124, false, (40120046257/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨235, false, (684799/1000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨56, false, (529452133447/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨38, false, (15242003547/31250000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨23, false, (269801903613/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (308605849799/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (206110709693/2000000000000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (197224568567/2000000000000)⟩, ⟨456, true, (89136147097/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (6445658361/62500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (23263385709/200000000000)⟩, ⟨127, true, (44485763621/250000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (428187945097/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (77061084067/250000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (8761059681/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (6919637639/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (5526218199/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((5526218199/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (100336880747/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((100336880747/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (18538284129/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((18538284129/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (126134094559/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((126134094559/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (622471129341/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((622471129341/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (139843306389/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((139843306389/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (89757480891/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((89757480891/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (205651/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((205651/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (74330187579/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((74330187579/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (9696382029/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((9696382029/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (172439/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((172439/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (685447/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((685447/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (153644864101/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((153644864101/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (48640011089/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((48640011089/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (9787060427/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((9787060427/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (172439/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((172439/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (40120046257/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((40120046257/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (277282647889/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((277282647889/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (684799/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((684799/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (170341714957/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((170341714957/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (818623176299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((818623176299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (529452133447/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((529452133447/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (16350639403/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((16350639403/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (760108247397/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((760108247397/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (15242003547/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((15242003547/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (27757332423/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((27757332423/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (205651/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((205651/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (172938915933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((172938915933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (55733167743/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((55733167743/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (151409196279/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((151409196279/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (119986722669/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((119986722669/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (558750440127/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((558750440127/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (269801903613/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((269801903613/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (308605849799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-308605849799/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,7) false (206110709693/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 7 true
              [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8])] ((-206110709693/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (197224568567/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-197224568567/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (89136147097/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-89136147097/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,7,8) false (6445658361/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-6445658361/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (50735701073/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-50735701073/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (547145011641/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-547145011641/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (123865905441/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-123865905441/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (44349/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-44349/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (23263385709/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-23263385709/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (44485763621/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-44485763621/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (528058413179/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-528058413179/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (428187945097/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-428187945097/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (77061084067/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-77061084067/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (8761059681/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-8761059681/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (6919637639/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-6919637639/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 2 1 8 9
def clause : Clause := [[(1,[128, 69]), (-1,[189, 26]), (-1,[289, 16]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (1352569/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (1,[367]), (-1,[137]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(-1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(1,[35, 16]), (-1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(1,[46, 258]), (-1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 3 7 0 1 8 9
def clause : Clause := [[(-1,[18, 379]), (-1,[189, 37]), (1,[89, 137]), (-1,[19, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C123

namespace C124
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C124

namespace C125
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (111/200) (38/125) (38/125) (1352569/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (111/200) (77061084067/250000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (77061084067/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-77061084067/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    signed_clause hs C123.terms (by
      have h := p.upper_area.2
      norm_num [C123.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C124.terms (by
      have h := p.upper_area.1
      norm_num [C124.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [28, 41], ⟨367, false, (111377/500000)⟩⟩, ⟨.polynomial 1, [94, 85, 73], ⟨25, true, (148357/500000)⟩⟩, ⟨.polynomial 2, [30, 90, 87], ⟨356, false, (112651/250000)⟩⟩, ⟨.polynomial 3, [78, 76, 58], ⟨245, true, (22767/62500)⟩⟩, ⟨.polynomial 4, [79, 72, 53], ⟨247, true, (57811/200000)⟩⟩, ⟨.polynomial 5, [77, 75, 49], ⟨125, true, (363943/1000000)⟩⟩, ⟨.polynomial 6, [69, 62, 53], ⟨349, true, (114893/250000)⟩⟩, ⟨.polynomial 7, [64, 63, 42], ⟨389, true, (28913/100000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (28913/100000)⟩, ⟨349, true, (114893/250000)⟩, ⟨125, true, (363943/1000000)⟩, ⟨247, true, (57811/200000)⟩, ⟨245, true, (22767/62500)⟩, ⟨356, false, (112651/250000)⟩, ⟨25, true, (148357/500000)⟩, ⟨367, false, (111377/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [12, 64, 43], ⟨378, false, (54559/125000)⟩⟩, ⟨.polynomial 8, [63, 60, 53], ⟨145, true, (71153/250000)⟩⟩, ⟨.polynomial 9, [105, 76, 102, 79, 22], ⟨29, true, (126257/1000000)⟩⟩, ⟨.polynomial 10, [87, 84, 86, 5, 28], ⟨126, true, (60113/500000)⟩⟩, ⟨.polynomial 11, [87, 83, 86, 85, 29], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [103, 75, 100, 78, 42], ⟨358, true, (164849/1000000)⟩⟩, ⟨.polynomial 13, [105, 74, 102, 78, 41], ⟨346, true, (35427/250000)⟩⟩, ⟨.polynomial 14, [105, 75, 103, 76, 42], ⟨356, true, (40251/200000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (40251/200000)⟩, ⟨346, true, (35427/250000)⟩, ⟨358, true, (164849/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (60113/500000)⟩, ⟨29, true, (126257/1000000)⟩, ⟨145, true, (71153/250000)⟩, ⟨378, false, (54559/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [95, 78, 94, 79, 7], ⟨234, true, (117737/1000000)⟩⟩, ⟨.polynomial 16, [0, 63, 91, 79, 25], ⟨248, true, (50781/500000)⟩⟩, ⟨.polynomial 17, [0, 70, 92, 71, 35], ⟨489, true, (107227/1000000)⟩⟩, ⟨.polynomial 18, [83, 72, 81, 9, 28], ⟨148, true, (149637/1000000)⟩⟩, ⟨.polynomial 19, [106, 92, 104, 16, 52], ⟨457, true, (104251/1000000)⟩⟩, ⟨.polynomial 20, [111, 62, 105, 5, 43], ⟨357, true, (78627/500000)⟩⟩, ⟨.polynomial 21, [111, 72, 104, 86, 27], ⟨14, true, (55383/250000)⟩⟩, ⟨.polynomial 22, [112, 65, 105, 84, 28], ⟨15, true, (130737/1000000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (130737/1000000)⟩, ⟨14, true, (55383/250000)⟩, ⟨357, true, (78627/500000)⟩, ⟨457, true, (104251/1000000)⟩, ⟨148, true, (149637/1000000)⟩, ⟨489, true, (107227/1000000)⟩, ⟨248, true, (50781/500000)⟩, ⟨234, true, (117737/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [112, 69, 109, 84, 21], ⟨16, true, (23033/200000)⟩⟩, ⟨.polynomial 24, [112, 78, 108, 87, 31], ⟨48, true, (146547/1000000)⟩⟩, ⟨.polynomial 25, [104, 7, 92, 88, 30], ⟨248, true, (59853/500000)⟩⟩, ⟨.polynomial 26, [16, 77, 109, 101, 50], ⟨129, true, (24407/200000)⟩⟩, ⟨.polynomial 27, [105, 63, 94, 84, 32], ⟨279, true, (14537/100000)⟩⟩, ⟨.polynomial 28, [93, 114, 89, 115, 14, 5, 57], ⟨146, true, (45083/200000)⟩⟩, ⟨.polynomial 29, [94, 114, 81, 120, 93, 6, 54], ⟨137, true, (212153/1000000)⟩⟩, ⟨.polynomial 30, [69, 125, 97, 6, 3, 112, 43], ⟨69, true, (76293/500000)⟩⟩]
def state3 : List Endpoint := [⟨69, true, (76293/500000)⟩, ⟨137, true, (212153/1000000)⟩, ⟨146, true, (45083/200000)⟩, ⟨279, true, (14537/100000)⟩, ⟨129, true, (24407/200000)⟩, ⟨248, true, (59853/500000)⟩, ⟨48, true, (146547/1000000)⟩, ⟨16, true, (23033/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [97, 113, 85, 120, 94, 117, 38], ⟨46, true, (14231/125000)⟩⟩, ⟨.polynomial 32, [122, 106, 93, 31, 121, 27, 52], ⟨16, true, (127611/1000000)⟩⟩, ⟨.polynomial 33, [85, 100, 82, 6, 14, 5, 49], ⟨178, true, (453/4000)⟩⟩, ⟨.polynomial 34, [31, 95, 108, 99, 110, 96, 53], ⟨456, true, (229259/1000000)⟩⟩, ⟨.polynomial 35, [111, 5, 104, 100, 31, 96, 54], ⟨467, true, (8357/50000)⟩⟩, ⟨.polynomial 36, [13, 95, 80, 125, 120, 97, 34], ⟨18, true, (179049/1000000)⟩⟩, ⟨.polynomial 37, [88, 118, 10, 23, 112, 98, 54], ⟨369, true, (33581/250000)⟩⟩, ⟨.polynomial 38, [37, 90, 111, 16, 123, 115, 42], ⟨27, true, (96431/500000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (96431/500000)⟩, ⟨369, true, (33581/250000)⟩, ⟨18, true, (179049/1000000)⟩, ⟨467, true, (8357/50000)⟩, ⟨456, true, (229259/1000000)⟩, ⟨178, true, (453/4000)⟩, ⟨16, true, (127611/1000000)⟩, ⟨46, true, (14231/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨27, true, (96431/500000)⟩, ⟨369, true, (33581/250000)⟩, ⟨18, true, (179049/1000000)⟩, ⟨467, true, (8357/50000)⟩, ⟨456, true, (229259/1000000)⟩, ⟨178, true, (453/4000)⟩, ⟨16, true, (127611/1000000)⟩, ⟨46, true, (14231/125000)⟩, ⟨69, true, (76293/500000)⟩, ⟨137, true, (212153/1000000)⟩, ⟨146, true, (45083/200000)⟩, ⟨279, true, (14537/100000)⟩, ⟨129, true, (24407/200000)⟩, ⟨248, true, (59853/500000)⟩, ⟨48, true, (146547/1000000)⟩, ⟨15, true, (130737/1000000)⟩, ⟨14, true, (55383/250000)⟩, ⟨357, true, (78627/500000)⟩, ⟨457, true, (104251/1000000)⟩, ⟨148, true, (149637/1000000)⟩, ⟨356, true, (40251/200000)⟩, ⟨346, true, (35427/250000)⟩, ⟨358, true, (164849/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (60113/500000)⟩, ⟨389, true, (28913/100000)⟩, ⟨349, true, (114893/250000)⟩, ⟨367, false, (111377/500000)⟩, ⟨189, false, (5526218199/10000000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨139, false, (139843306389/250000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨349, false, (74330187579/100000000000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨235, false, (684799/1000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨38, false, (15242003547/31250000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨23, false, (269801903613/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (428187945097/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 32, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 87, 90, 91, 92, 93, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 112, 113, 114, 115, 116, 118, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 134, 135, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [97, 72, 66, 16, 96, 10, 31], ⟨67, true, (33453/250000)⟩⟩, ⟨.polynomial 40, [62, 82, 26, 73, 76, 20, 31], ⟨378, true, (46867/250000)⟩⟩, ⟨.polynomial 41, [63, 12, 64, 74, 65, 21, 32], ⟨678, true, (26249/200000)⟩⟩, ⟨.polynomial 42, [104, 75, 18, 83, 103, 21, 38], ⟨47, true, (78649/500000)⟩⟩, ⟨.polynomial 43, [26, 10, 99, 81, 102, 73, 58], ⟨168, true, (168609/1000000)⟩⟩, ⟨.polynomial 44, [106, 69, 20, 80, 105, 70, 40], ⟨79, true, (124783/1000000)⟩⟩, ⟨.polynomial 45, [6, 102, 92], ⟨25, true, (189431/500000)⟩⟩, ⟨.polynomial 46, [61, 103, 24], ⟨37, false, (11447/20000)⟩⟩]
def state5 : List Endpoint := [⟨37, false, (11447/20000)⟩, ⟨25, true, (189431/500000)⟩, ⟨79, true, (124783/1000000)⟩, ⟨168, true, (168609/1000000)⟩, ⟨47, true, (78649/500000)⟩, ⟨678, true, (26249/200000)⟩, ⟨378, true, (46867/250000)⟩, ⟨67, true, (33453/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [107, 14, 85], ⟨13, true, (313611/1000000)⟩⟩, ⟨.polynomial 48, [108, 17, 10], ⟨39, true, (37991/100000)⟩⟩, ⟨.polynomial 49, [6, 106, 28], ⟨45, true, (354549/1000000)⟩⟩, ⟨.polynomial 50, [107, 10, 77], ⟨56, true, (79953/250000)⟩⟩, ⟨.polynomial 51, [104, 99, 32], ⟨235, true, (77451/200000)⟩⟩, ⟨.polynomial 52, [105, 37, 90], ⟨123, true, (153113/500000)⟩⟩, ⟨.polynomial 53, [106, 37, 15], ⟨239, true, (358467/1000000)⟩⟩, ⟨.polynomial 54, [104, 102, 19], ⟨245, true, (415259/1000000)⟩⟩]
def state6 : List Endpoint := [⟨245, true, (415259/1000000)⟩, ⟨239, true, (358467/1000000)⟩, ⟨123, true, (153113/500000)⟩, ⟨235, true, (77451/200000)⟩, ⟨56, true, (79953/250000)⟩, ⟨45, true, (354549/1000000)⟩, ⟨39, true, (37991/100000)⟩, ⟨13, true, (313611/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [105, 101, 19], ⟨247, true, (17657/50000)⟩⟩, ⟨.polynomial 56, [103, 28, 82], ⟨259, true, (33137/100000)⟩⟩, ⟨.polynomial 57, [103, 102, 15], ⟨278, true, (63449/200000)⟩⟩, ⟨.polynomial 58, [36, 94, 84], ⟨359, true, (171627/500000)⟩⟩, ⟨.polynomial 59, [18, 95, 81], ⟨389, true, (93367/250000)⟩⟩, ⟨.polynomial 60, [39, 93, 89], ⟨145, true, (290251/1000000)⟩⟩, ⟨.polynomial 61, [27, 86, 83], ⟨189, true, (1197/4000)⟩⟩, ⟨.polynomial 62, [6, 82], ⟨47, true, (160259/1000000)⟩⟩]
def state7 : List Endpoint := [⟨47, true, (160259/1000000)⟩, ⟨189, true, (1197/4000)⟩, ⟨145, true, (290251/1000000)⟩, ⟨389, true, (93367/250000)⟩, ⟨359, true, (171627/500000)⟩, ⟨278, true, (63449/200000)⟩, ⟨259, true, (33137/100000)⟩, ⟨247, true, (17657/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [6, 82], ⟨59, true, (137039/1000000)⟩⟩, ⟨.polynomial 64, [25, 64], ⟨29, true, (128249/1000000)⟩⟩, ⟨.polynomial 65, [17, 18], ⟨17, true, (138151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [86, 116, 34, 129, 125, 118, 106], ⟨368, true, (61979/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [86, 114, 124, 28, 132, 82], ⟨37, false, (8643/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [87, 115, 125, 29, 89, 75], ⟨237, false, (64289/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [88, 116, 126, 30, 89, 74], ⟨247, false, (562693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [89, 117, 127, 31, 132, 18], ⟨357, true, (167613/1000000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (167613/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨237, false, (64289/125000)⟩, ⟨37, false, (8643/15625)⟩, ⟨368, true, (61979/500000)⟩, ⟨17, true, (138151/1000000)⟩, ⟨29, true, (128249/1000000)⟩, ⟨59, true, (137039/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [90, 118, 128, 32, 21, 16], ⟨457, true, (119333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [91, 119, 129, 33, 49, 123, 64], ⟨147, false, (115957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [88, 54, 22, 133, 25, 49], ⟨16, true, (68353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [89, 55, 23, 134, 89], ⟨356, false, (6403/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [90, 56, 24, 135, 87, 16], ⟨369, false, (339853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [90, 114, 2, 136, 91, 52], ⟨56, false, (131273/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [91, 115, 3, 137, 52, 117, 57], ⟨468, true, (55729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [91, 11, 132, 138, 12, 48, 44], ⟨167, true, (34609/250000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (34609/250000)⟩, ⟨468, true, (55729/500000)⟩, ⟨56, false, (131273/250000)⟩, ⟨369, false, (339853/1000000)⟩, ⟨356, false, (6403/15625)⟩, ⟨16, true, (68353/500000)⟩, ⟨147, false, (115957/500000)⟩, ⟨457, true, (119333/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨167, true, (34609/250000)⟩, ⟨468, true, (55729/500000)⟩, ⟨56, false, (131273/250000)⟩, ⟨369, false, (339853/1000000)⟩, ⟨356, false, (6403/15625)⟩, ⟨147, false, (115957/500000)⟩, ⟨457, true, (119333/1000000)⟩, ⟨357, true, (167613/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨237, false, (64289/125000)⟩, ⟨37, false, (8643/15625)⟩, ⟨368, true, (61979/500000)⟩, ⟨17, true, (138151/1000000)⟩, ⟨29, true, (128249/1000000)⟩, ⟨59, true, (137039/1000000)⟩, ⟨47, true, (160259/1000000)⟩, ⟨189, true, (1197/4000)⟩, ⟨145, true, (290251/1000000)⟩, ⟨389, true, (93367/250000)⟩, ⟨278, true, (63449/200000)⟩, ⟨247, true, (17657/50000)⟩, ⟨245, true, (415259/1000000)⟩, ⟨239, true, (358467/1000000)⟩, ⟨123, true, (153113/500000)⟩, ⟨235, true, (77451/200000)⟩, ⟨56, true, (79953/250000)⟩, ⟨39, true, (37991/100000)⟩, ⟨13, true, (313611/1000000)⟩, ⟨25, true, (189431/500000)⟩, ⟨79, true, (124783/1000000)⟩, ⟨168, true, (168609/1000000)⟩, ⟨67, true, (33453/250000)⟩, ⟨369, true, (33581/250000)⟩, ⟨18, true, (179049/1000000)⟩, ⟨178, true, (453/4000)⟩, ⟨46, true, (14231/125000)⟩, ⟨279, true, (14537/100000)⟩, ⟨129, true, (24407/200000)⟩, ⟨248, true, (59853/500000)⟩, ⟨48, true, (146547/1000000)⟩, ⟨356, true, (40251/200000)⟩, ⟨346, true, (35427/250000)⟩, ⟨126, true, (60113/500000)⟩, ⟨349, true, (114893/250000)⟩, ⟨367, false, (111377/500000)⟩, ⟨189, false, (5526218199/10000000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨139, false, (139843306389/250000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨349, false, (74330187579/100000000000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨38, false, (15242003547/31250000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (428187945097/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 39, 41, 42, 45, 47, 51, 52, 53, 54, 60, 61, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 139, 141, 142, 143, 144] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [66, 6, 106, 15, 104, 82, 79], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [3, 79, 32, 107, 67, 36], ⟨47, false, (212711/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 80, 33, 108, 41, 87, 3], ⟨478, true, (13219/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [65, 91, 45, 105, 24, 96, 20], ⟨456, true, (236211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [66, 92, 46, 106, 24, 95, 87], ⟨467, true, (43943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 93, 47, 107, 103, 48, 87], ⟨469, true, (387741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 94, 48, 108, 42, 92, 5], ⟨679, true, (52993/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 95, 49, 109, 101, 25, 23], ⟨689, true, (381539/1000000)⟩⟩]
def state10 : List Endpoint := [⟨689, true, (381539/1000000)⟩, ⟨679, true, (52993/500000)⟩, ⟨469, true, (387741/1000000)⟩, ⟨467, true, (43943/250000)⟩, ⟨456, true, (236211/1000000)⟩, ⟨478, true, (13219/125000)⟩, ⟨47, false, (212711/500000)⟩, ⟨179, true, (118069/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [17, 95, 103, 110, 118, 35, 20], ⟨16, true, (2204/15625)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [18, 96, 104, 111, 22, 35, 38], ⟨69, true, (85771/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [18, 5, 105, 109, 108, 46], ⟨269, true, (17341/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [19, 6, 106, 110, 69, 16], ⟨167, false, (149413/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [72, 6, 1, 111, 50, 106], ⟨268, true, (47059/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 94, 49, 33, 114, 103, 31], ⟨378, true, (103937/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [69, 90, 50, 33, 35, 99, 98], ⟨457, true, (1597/12500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [68, 96, 101, 106, 38, 115, 52], ⟨127, true, (195881/1000000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (195881/1000000)⟩, ⟨457, true, (1597/12500)⟩, ⟨378, true, (103937/500000)⟩, ⟨268, true, (47059/500000)⟩, ⟨167, false, (149413/500000)⟩, ⟨269, true, (17341/125000)⟩, ⟨69, true, (85771/500000)⟩, ⟨16, true, (2204/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 92, 102, 2, 38, 110], ⟨279, true, (157243/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 97, 100, 2, 52, 42, 8], ⟨67, true, (79351/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [66, 98, 101, 3, 57, 123, 51], ⟨78, true, (206691/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [67, 99, 102, 4, 60, 59, 107], ⟨367, true, (30483/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [67, 19, 101, 103, 21, 50, 12], ⟨678, true, (88561/500000)⟩⟩, ⟨.polynomial 66, [115, 93], ⟨89, true, (454223/1000000)⟩⟩, ⟨.polynomial 67, [130, 90], ⟨58, true, (443739/1000000)⟩⟩, ⟨.polynomial 0, [3, 101], ⟨35, true, (360891/500000)⟩⟩]
def state12 : List Endpoint := [⟨35, true, (360891/500000)⟩, ⟨58, true, (443739/1000000)⟩, ⟨89, true, (454223/1000000)⟩, ⟨678, true, (88561/500000)⟩, ⟨367, true, (30483/250000)⟩, ⟨78, true, (206691/1000000)⟩, ⟨67, true, (79351/500000)⟩, ⟨279, true, (157243/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨35, true, (360891/500000)⟩, ⟨58, true, (443739/1000000)⟩, ⟨89, true, (454223/1000000)⟩, ⟨678, true, (88561/500000)⟩, ⟨78, true, (206691/1000000)⟩, ⟨67, true, (79351/500000)⟩, ⟨279, true, (157243/1000000)⟩, ⟨127, true, (195881/1000000)⟩, ⟨457, true, (1597/12500)⟩, ⟨378, true, (103937/500000)⟩, ⟨268, true, (47059/500000)⟩, ⟨167, false, (149413/500000)⟩, ⟨269, true, (17341/125000)⟩, ⟨69, true, (85771/500000)⟩, ⟨16, true, (2204/15625)⟩, ⟨689, true, (381539/1000000)⟩, ⟨679, true, (52993/500000)⟩, ⟨467, true, (43943/250000)⟩, ⟨456, true, (236211/1000000)⟩, ⟨478, true, (13219/125000)⟩, ⟨47, false, (212711/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (34609/250000)⟩, ⟨369, false, (339853/1000000)⟩, ⟨356, false, (6403/15625)⟩, ⟨357, true, (167613/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨37, false, (8643/15625)⟩, ⟨368, true, (61979/500000)⟩, ⟨59, true, (137039/1000000)⟩, ⟨47, true, (160259/1000000)⟩, ⟨235, true, (77451/200000)⟩, ⟨25, true, (189431/500000)⟩, ⟨369, true, (33581/250000)⟩, ⟨178, true, (453/4000)⟩, ⟨129, true, (24407/200000)⟩, ⟨248, true, (59853/500000)⟩, ⟨346, true, (35427/250000)⟩, ⟨367, false, (111377/500000)⟩, ⟨189, false, (5526218199/10000000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨139, false, (139843306389/250000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨38, false, (15242003547/31250000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 27, 28, 31, 32, 34, 35, 38, 39, 48, 52, 56, 58, 61, 62, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125, 126, 127, 128, 130, 131, 133, 134, 135] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [85, 16], ⟨249, true, (176459/250000)⟩⟩, ⟨.polynomial 69, [86, 17], ⟨289, true, (176459/250000)⟩⟩, ⟨.polynomial 70, [98, 94, 12], ⟨28, true, (140059/500000)⟩⟩, ⟨.polynomial 71, [98, 17, 82], ⟨13, true, (20441/62500)⟩⟩, ⟨.polynomial 72, [99, 96, 32], ⟨38, true, (154979/500000)⟩⟩, ⟨.polynomial 73, [100, 18, 38], ⟨39, true, (199433/500000)⟩⟩, ⟨.polynomial 74, [36, 100, 14], ⟨45, true, (381019/1000000)⟩⟩, ⟨.polynomial 75, [101, 12, 78], ⟨56, true, (172351/500000)⟩⟩]
def state13 : List Endpoint := [⟨56, true, (172351/500000)⟩, ⟨45, true, (381019/1000000)⟩, ⟨39, true, (199433/500000)⟩, ⟨38, true, (154979/500000)⟩, ⟨13, true, (20441/62500)⟩, ⟨28, true, (140059/500000)⟩, ⟨289, true, (176459/250000)⟩, ⟨249, true, (176459/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [99, 20, 41], ⟨239, true, (91513/250000)⟩⟩, ⟨.polynomial 3, [97, 96, 27], ⟨245, true, (422211/1000000)⟩⟩, ⟨.polynomial 4, [98, 95, 27], ⟨247, true, (90443/250000)⟩⟩, ⟨.polynomial 5, [97, 18, 84], ⟨125, true, (381881/1000000)⟩⟩, ⟨.polynomial 77, [97, 22, 15], ⟨278, true, (4553/12500)⟩⟩, ⟨.polynomial 78, [38, 91, 83], ⟨359, true, (353613/1000000)⟩⟩, ⟨.polynomial 7, [23, 92, 83], ⟨389, true, (196937/500000)⟩⟩, ⟨.polynomial 8, [23, 90, 88], ⟨145, true, (1961/6250)⟩⟩]
def state14 : List Endpoint := [⟨145, true, (1961/6250)⟩, ⟨389, true, (196937/500000)⟩, ⟨359, true, (353613/1000000)⟩, ⟨278, true, (4553/12500)⟩, ⟨125, true, (381881/1000000)⟩, ⟨247, true, (90443/250000)⟩, ⟨245, true, (422211/1000000)⟩, ⟨239, true, (91513/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [91, 90, 37], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 80, [90, 88, 39], ⟨156, true, (81109/250000)⟩⟩, ⟨.polynomial 81, [52, 39, 87], ⟨189, true, (324319/1000000)⟩⟩, ⟨.polynomial 82, [19, 112, 15, 48, 79], ⟨15, true, (5891/40000)⟩⟩, ⟨.polynomial 9, [117, 18, 17, 55, 70], ⟨29, true, (25989/200000)⟩⟩, ⟨.polynomial 10, [110, 108, 109, 9, 75], ⟨126, true, (30661/250000)⟩⟩, ⟨.polynomial 83, [110, 28, 21, 107, 48], ⟨269, true, (71323/500000)⟩⟩, ⟨.polynomial 84, [111, 21, 59, 0, 76], ⟨268, true, (95939/1000000)⟩⟩]
def state15 : List Endpoint := [⟨268, true, (95939/1000000)⟩, ⟨269, true, (71323/500000)⟩, ⟨126, true, (30661/250000)⟩, ⟨29, true, (25989/200000)⟩, ⟨15, true, (5891/40000)⟩, ⟨189, true, (324319/1000000)⟩, ⟨156, true, (81109/250000)⟩, ⟨149, true, (304069/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [24, 103, 119, 104, 86], ⟨356, true, (205909/1000000)⟩⟩, ⟨.polynomial 17, [61, 101, 24, 102, 79], ⟨489, true, (27817/250000)⟩⟩, ⟨.polynomial 18, [109, 103, 107, 10, 73], ⟨148, true, (38807/250000)⟩⟩, ⟨.polynomial 85, [27, 113, 121, 58, 94], ⟨357, true, (171919/1000000)⟩⟩, ⟨.polynomial 86, [28, 100, 8, 14, 74], ⟨59, true, (14491/100000)⟩⟩, ⟨.polynomial 21, [25, 12, 122, 112, 73], ⟨14, true, (130079/500000)⟩⟩, ⟨.polynomial 23, [125, 12, 22, 109, 54], ⟨16, true, (151857/1000000)⟩⟩, ⟨.polynomial 87, [61, 117, 125, 20, 97], ⟨457, true, (64129/500000)⟩⟩]
def state16 : List Endpoint := [⟨457, true, (64129/500000)⟩, ⟨16, true, (151857/1000000)⟩, ⟨14, true, (130079/500000)⟩, ⟨59, true, (14491/100000)⟩, ⟨357, true, (171919/1000000)⟩, ⟨148, true, (38807/250000)⟩, ⟨489, true, (27817/250000)⟩, ⟨356, true, (205909/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 88, [126, 19, 36, 118, 98], ⟨578, true, (140273/1000000)⟩⟩, ⟨.polynomial 24, [28, 110, 34, 114, 78], ⟨48, true, (19523/125000)⟩⟩, ⟨.polynomial 25, [124, 8, 32, 115, 77], ⟨248, true, (122079/1000000)⟩⟩, ⟨.polynomial 26, [14, 18, 128, 34, 93], ⟨129, true, (8039/62500)⟩⟩, ⟨.polynomial 27, [27, 105, 34, 114, 79], ⟨279, true, (10009/62500)⟩⟩, ⟨.polynomial 89, [36, 106, 0, 11, 85], ⟨479, true, (96801/1000000)⟩⟩, ⟨.polynomial 28, [121, 30, 117, 31, 75, 18, 101], ⟨146, true, (8627/31250)⟩⟩, ⟨.polynomial 29, [122, 133, 114, 39, 121, 19, 98], ⟨137, true, (44491/200000)⟩⟩]
def state17 : List Endpoint := [⟨137, true, (44491/200000)⟩, ⟨146, true, (8627/31250)⟩, ⟨479, true, (96801/1000000)⟩, ⟨279, true, (10009/62500)⟩, ⟨129, true, (8039/62500)⟩, ⟨248, true, (122079/1000000)⟩, ⟨48, true, (19523/125000)⟩, ⟨578, true, (140273/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨137, true, (44491/200000)⟩, ⟨146, true, (8627/31250)⟩, ⟨479, true, (96801/1000000)⟩, ⟨279, true, (10009/62500)⟩, ⟨129, true, (8039/62500)⟩, ⟨248, true, (122079/1000000)⟩, ⟨48, true, (19523/125000)⟩, ⟨578, true, (140273/1000000)⟩, ⟨457, true, (64129/500000)⟩, ⟨16, true, (151857/1000000)⟩, ⟨14, true, (130079/500000)⟩, ⟨59, true, (14491/100000)⟩, ⟨357, true, (171919/1000000)⟩, ⟨148, true, (38807/250000)⟩, ⟨356, true, (205909/1000000)⟩, ⟨268, true, (95939/1000000)⟩, ⟨269, true, (71323/500000)⟩, ⟨126, true, (30661/250000)⟩, ⟨15, true, (5891/40000)⟩, ⟨189, true, (324319/1000000)⟩, ⟨389, true, (196937/500000)⟩, ⟨247, true, (90443/250000)⟩, ⟨245, true, (422211/1000000)⟩, ⟨56, true, (172351/500000)⟩, ⟨39, true, (199433/500000)⟩, ⟨38, true, (154979/500000)⟩, ⟨13, true, (20441/62500)⟩, ⟨289, true, (176459/250000)⟩, ⟨249, true, (176459/250000)⟩, ⟨35, true, (360891/500000)⟩, ⟨89, true, (454223/1000000)⟩, ⟨678, true, (88561/500000)⟩, ⟨78, true, (206691/1000000)⟩, ⟨167, false, (149413/500000)⟩, ⟨689, true, (381539/1000000)⟩, ⟨478, true, (13219/125000)⟩, ⟨47, false, (212711/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨369, false, (339853/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨37, false, (8643/15625)⟩, ⟨368, true, (61979/500000)⟩, ⟨25, true, (189431/500000)⟩, ⟨346, true, (35427/250000)⟩, ⟨367, false, (111377/500000)⟩, ⟨189, false, (5526218199/10000000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨38, false, (15242003547/31250000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 25, 29, 30, 32, 34, 35, 36, 38, 39, 40, 42, 43, 44, 51, 55, 59, 60, 61, 63, 66, 67, 68, 72, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [19, 100, 27, 9, 4, 96, 55], ⟨69, true, (194357/1000000)⟩⟩, ⟨.polynomial 31, [89, 97, 82, 100, 86, 24, 51], ⟨46, true, (127463/1000000)⟩⟩, ⟨.polynomial 33, [81, 29, 37, 6, 15, 5, 60], ⟨178, true, (60371/500000)⟩⟩, ⟨.polynomial 34, [25, 86, 94, 90, 95, 87, 63], ⟨456, true, (3734/15625)⟩⟩, ⟨.polynomial 35, [96, 4, 93, 91, 25, 87, 64], ⟨467, true, (90531/500000)⟩⟩, ⟨.polynomial 90, [24, 104, 35, 88, 102, 46, 43], ⟨18, true, (246967/1000000)⟩⟩, ⟨.polynomial 91, [25, 101, 33, 89, 10, 47, 61], ⟨369, true, (145463/1000000)⟩⟩, ⟨.polynomial 38, [49, 86, 97, 17, 105, 100, 55], ⟨27, true, (53781/250000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (53781/250000)⟩, ⟨369, true, (145463/1000000)⟩, ⟨18, true, (246967/1000000)⟩, ⟨467, true, (90531/500000)⟩, ⟨456, true, (3734/15625)⟩, ⟨178, true, (60371/500000)⟩, ⟨46, true, (127463/1000000)⟩, ⟨69, true, (194357/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [31, 87, 84, 18, 106, 9, 56], ⟨67, true, (81189/500000)⟩⟩, ⟨.polynomial 40, [83, 96, 29, 88, 91, 22, 56], ⟨378, true, (26201/125000)⟩⟩, ⟨.polynomial 42, [39, 89, 28, 96, 36, 18, 61], ⟨47, true, (90787/500000)⟩⟩, ⟨.polynomial 92, [37, 13, 108, 97, 35, 90, 47], ⟨139, true, (110709/500000)⟩⟩, ⟨.polynomial 93, [38, 46, 0, 108, 109, 53, 77], ⟨168, true, (25803/125000)⟩⟩, ⟨.polynomial 44, [42, 50, 31, 95, 39, 88, 64], ⟨79, true, (157223/1000000)⟩⟩, ⟨.polynomial 94, [114, 12, 106], ⟨24, true, (313463/1000000)⟩⟩, ⟨.polynomial 45, [7, 113, 105], ⟨25, true, (100281/250000)⟩⟩]
def state19 : List Endpoint := [⟨25, true, (100281/250000)⟩, ⟨24, true, (313463/1000000)⟩, ⟨79, true, (157223/1000000)⟩, ⟨168, true, (25803/125000)⟩, ⟨139, true, (110709/500000)⟩, ⟨47, true, (90787/500000)⟩, ⟨378, true, (26201/125000)⟩, ⟨67, true, (81189/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 95, [115, 14, 59], ⟨34, true, (362171/1000000)⟩⟩, ⟨.polynomial 47, [116, 26, 100], ⟨13, true, (337857/1000000)⟩⟩, ⟨.polynomial 48, [117, 17, 11], ⟨39, true, (21641/50000)⟩⟩, ⟨.polynomial 49, [8, 117, 27], ⟨45, true, (25177/62500)⟩⟩, ⟨.polynomial 50, [118, 11, 96], ⟨56, true, (174189/500000)⟩⟩, ⟨.polynomial 96, [53, 7, 95], ⟨89, true, (228457/500000)⟩⟩, ⟨.polynomial 53, [117, 38, 15], ⟨239, true, (381109/1000000)⟩⟩, ⟨.polynomial 54, [115, 114, 19], ⟨245, true, (26561/62500)⟩⟩]
def state20 : List Endpoint := [⟨245, true, (26561/62500)⟩, ⟨239, true, (381109/1000000)⟩, ⟨89, true, (228457/500000)⟩, ⟨56, true, (174189/500000)⟩, ⟨45, true, (25177/62500)⟩, ⟨39, true, (21641/50000)⟩, ⟨13, true, (337857/1000000)⟩, ⟨34, true, (362171/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [116, 113, 19], ⟨247, true, (183531/500000)⟩⟩, ⟨.polynomial 57, [114, 40, 56], ⟨278, true, (366061/1000000)⟩⟩, ⟨.polynomial 97, [112, 108, 28], ⟨349, true, (463373/1000000)⟩⟩, ⟨.polynomial 58, [39, 109, 102], ⟨359, true, (357919/1000000)⟩⟩, ⟨.polynomial 98, [111, 72, 61], ⟨137, false, (21429/50000)⟩⟩, ⟨.polynomial 99, [0, 111, 75], ⟨139, false, (268127/500000)⟩⟩, ⟨.polynomial 59, [20, 112, 104], ⟨389, true, (49451/125000)⟩⟩, ⟨.polynomial 60, [39, 110, 109], ⟨145, true, (157129/500000)⟩⟩]
def state21 : List Endpoint := [⟨145, true, (157129/500000)⟩, ⟨389, true, (49451/125000)⟩, ⟨139, false, (268127/500000)⟩, ⟨137, false, (21429/50000)⟩, ⟨359, true, (357919/1000000)⟩, ⟨349, true, (463373/1000000)⟩, ⟨278, true, (366061/1000000)⟩, ⟨247, true, (183531/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 100, [111, 34, 69], ⟨149, true, (30787/100000)⟩⟩, ⟨.polynomial 61, [30, 70, 107], ⟨189, true, (331811/1000000)⟩⟩, ⟨.polynomial 64, [26, 88], ⟨29, true, (143053/1000000)⟩⟩, ⟨.polynomial 65, [17, 75], ⟨17, true, (38793/250000)⟩⟩, ⟨.polynomial 101, [8, 85], ⟨589, true, (140133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [110, 129, 35, 137, 62, 131, 122], ⟨368, true, (129111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [110, 128, 136, 30, 18, 14], ⟨457, true, (32081/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [111, 129, 137, 31, 49, 132, 87], ⟨147, false, (112963/500000)⟩⟩]
def state22 : List Endpoint := [⟨147, false, (112963/500000)⟩, ⟨457, true, (32081/250000)⟩, ⟨368, true, (129111/1000000)⟩, ⟨589, true, (140133/1000000)⟩, ⟨17, true, (38793/250000)⟩, ⟨29, true, (143053/1000000)⟩, ⟨189, true, (331811/1000000)⟩, ⟨149, true, (30787/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨147, false, (112963/500000)⟩, ⟨457, true, (32081/250000)⟩, ⟨368, true, (129111/1000000)⟩, ⟨589, true, (140133/1000000)⟩, ⟨17, true, (38793/250000)⟩, ⟨29, true, (143053/1000000)⟩, ⟨189, true, (331811/1000000)⟩, ⟨149, true, (30787/100000)⟩, ⟨145, true, (157129/500000)⟩, ⟨389, true, (49451/125000)⟩, ⟨139, false, (268127/500000)⟩, ⟨137, false, (21429/50000)⟩, ⟨359, true, (357919/1000000)⟩, ⟨349, true, (463373/1000000)⟩, ⟨278, true, (366061/1000000)⟩, ⟨247, true, (183531/500000)⟩, ⟨245, true, (26561/62500)⟩, ⟨239, true, (381109/1000000)⟩, ⟨89, true, (228457/500000)⟩, ⟨56, true, (174189/500000)⟩, ⟨39, true, (21641/50000)⟩, ⟨13, true, (337857/1000000)⟩, ⟨34, true, (362171/1000000)⟩, ⟨25, true, (100281/250000)⟩, ⟨24, true, (313463/1000000)⟩, ⟨79, true, (157223/1000000)⟩, ⟨168, true, (25803/125000)⟩, ⟨47, true, (90787/500000)⟩, ⟨67, true, (81189/500000)⟩, ⟨27, true, (53781/250000)⟩, ⟨369, true, (145463/1000000)⟩, ⟨18, true, (246967/1000000)⟩, ⟨467, true, (90531/500000)⟩, ⟨178, true, (60371/500000)⟩, ⟨46, true, (127463/1000000)⟩, ⟨137, true, (44491/200000)⟩, ⟨479, true, (96801/1000000)⟩, ⟨279, true, (10009/62500)⟩, ⟨248, true, (122079/1000000)⟩, ⟨48, true, (19523/125000)⟩, ⟨578, true, (140273/1000000)⟩, ⟨59, true, (14491/100000)⟩, ⟨148, true, (38807/250000)⟩, ⟨356, true, (205909/1000000)⟩, ⟨126, true, (30661/250000)⟩, ⟨15, true, (5891/40000)⟩, ⟨289, true, (176459/250000)⟩, ⟨249, true, (176459/250000)⟩, ⟨35, true, (360891/500000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨37, false, (8643/15625)⟩, ⟨367, false, (111377/500000)⟩, ⟨189, false, (5526218199/10000000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨38, false, (15242003547/31250000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 38, 40, 42, 43, 45, 46, 47, 51, 53, 54, 57, 58, 67, 68, 69, 79, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [75, 43, 19, 106, 21, 45], ⟨16, true, (79867/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [76, 44, 20, 107, 21, 42], ⟨69, true, (49921/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [77, 45, 21, 108, 77], ⟨356, false, (190613/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [78, 46, 22, 109, 75, 15], ⟨369, false, (311799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [78, 94, 3, 110, 79, 49], ⟨56, false, (261161/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [79, 95, 4, 111, 27, 99], ⟨346, true, (143673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 96, 5, 112, 45, 98, 48], ⟨468, true, (114009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [80, 9, 110, 113, 11, 42, 40], ⟨167, true, (149249/1000000)⟩⟩]
def state23 : List Endpoint := [⟨167, true, (149249/1000000)⟩, ⟨468, true, (114009/1000000)⟩, ⟨346, true, (143673/1000000)⟩, ⟨56, false, (261161/500000)⟩, ⟨369, false, (311799/1000000)⟩, ⟨356, false, (190613/500000)⟩, ⟨69, true, (49921/250000)⟩, ⟨16, true, (79867/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 9, 113, 35, 112, 15, 92], ⟨179, true, (3049/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [4, 92, 37, 114, 80, 43], ⟨47, false, (84319/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 93, 38, 115, 49, 98, 3], ⟨478, true, (10799/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [78, 101, 55, 113, 27, 106, 19], ⟨456, true, (120933/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [79, 102, 56, 114, 59, 25, 19], ⟨469, true, (204499/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 103, 57, 115, 50, 102, 4], ⟨679, true, (27279/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 104, 58, 116, 60, 23, 20], ⟨689, true, (408643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [81, 3, 113, 114, 39, 38], ⟨26, true, (96313/1000000)⟩⟩]
def state24 : List Endpoint := [⟨26, true, (96313/1000000)⟩, ⟨689, true, (408643/1000000)⟩, ⟨679, true, (27279/250000)⟩, ⟨469, true, (204499/500000)⟩, ⟨456, true, (120933/500000)⟩, ⟨478, true, (10799/100000)⟩, ⟨47, false, (84319/200000)⟩, ⟨179, true, (3049/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [65, 48, 112, 115, 63, 53], ⟨269, true, (71563/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [66, 49, 113, 116, 80, 17], ⟨167, false, (74459/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [83, 5, 1, 117, 56, 64], ⟨268, true, (96399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 55, 56, 34, 120, 111, 28], ⟨378, true, (221829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [80, 5, 3, 1, 36, 108, 107], ⟨456, true, (125171/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [81, 102, 58, 35, 37, 109, 108], ⟨457, true, (16101/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [78, 103, 111, 2, 39, 68], ⟨279, true, (81197/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [78, 108, 109, 1, 45, 71, 44], ⟨37, true, (206553/500000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (206553/500000)⟩, ⟨279, true, (81197/500000)⟩, ⟨457, true, (16101/125000)⟩, ⟨456, true, (125171/500000)⟩, ⟨378, true, (221829/1000000)⟩, ⟨268, true, (96399/1000000)⟩, ⟨167, false, (74459/250000)⟩, ⟨269, true, (71563/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [79, 109, 110, 2, 58, 43, 23], ⟨67, true, (88211/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [80, 110, 111, 3, 19, 68, 115], ⟨367, true, (7697/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [80, 17, 62, 112, 65, 57, 44], ⟨78, true, (235491/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [81, 18, 63, 113, 20, 53, 12], ⟨678, true, (96217/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [80, 109, 19, 61, 36, 116, 115], ⟨457, true, (26047/200000)⟩⟩, ⟨.polynomial 0, [3, 112], ⟨35, true, (361501/500000)⟩⟩, ⟨.polynomial 68, [126, 16], ⟨249, true, (354483/500000)⟩⟩, ⟨.polynomial 69, [127, 17], ⟨289, true, (354483/500000)⟩⟩]
def state26 : List Endpoint := [⟨289, true, (354483/500000)⟩, ⟨249, true, (354483/500000)⟩, ⟨35, true, (361501/500000)⟩, ⟨457, true, (26047/200000)⟩, ⟨678, true, (96217/500000)⟩, ⟨78, true, (235491/1000000)⟩, ⟨367, true, (7697/62500)⟩, ⟨67, true, (88211/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨289, true, (354483/500000)⟩, ⟨249, true, (354483/500000)⟩, ⟨35, true, (361501/500000)⟩, ⟨457, true, (26047/200000)⟩, ⟨678, true, (96217/500000)⟩, ⟨78, true, (235491/1000000)⟩, ⟨367, true, (7697/62500)⟩, ⟨67, true, (88211/500000)⟩, ⟨37, true, (206553/500000)⟩, ⟨279, true, (81197/500000)⟩, ⟨456, true, (125171/500000)⟩, ⟨378, true, (221829/1000000)⟩, ⟨268, true, (96399/1000000)⟩, ⟨167, false, (74459/250000)⟩, ⟨269, true, (71563/500000)⟩, ⟨26, true, (96313/1000000)⟩, ⟨689, true, (408643/1000000)⟩, ⟨478, true, (10799/100000)⟩, ⟨47, false, (84319/200000)⟩, ⟨179, true, (3049/25000)⟩, ⟨167, true, (149249/1000000)⟩, ⟨346, true, (143673/1000000)⟩, ⟨369, false, (311799/1000000)⟩, ⟨356, false, (190613/500000)⟩, ⟨69, true, (49921/250000)⟩, ⟨16, true, (79867/500000)⟩, ⟨368, true, (129111/1000000)⟩, ⟨589, true, (140133/1000000)⟩, ⟨17, true, (38793/250000)⟩, ⟨29, true, (143053/1000000)⟩, ⟨139, false, (268127/500000)⟩, ⟨137, false, (21429/50000)⟩, ⟨247, true, (183531/500000)⟩, ⟨25, true, (100281/250000)⟩, ⟨79, true, (157223/1000000)⟩, ⟨47, true, (90787/500000)⟩, ⟨27, true, (53781/250000)⟩, ⟨369, true, (145463/1000000)⟩, ⟨178, true, (60371/500000)⟩, ⟨46, true, (127463/1000000)⟩, ⟨479, true, (96801/1000000)⟩, ⟨248, true, (122079/1000000)⟩, ⟨578, true, (140273/1000000)⟩, ⟨59, true, (14491/100000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨37, false, (8643/15625)⟩, ⟨367, false, (111377/500000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 26, 28, 29, 30, 31, 34, 35, 36, 37, 42, 43, 47, 55, 57, 59, 61, 62, 65, 66, 68, 70, 72, 73, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 102, [15, 39, 92], ⟨24, true, (39597/125000)⟩⟩, ⟨.polynomial 103, [100, 40, 22], ⟨34, true, (45517/125000)⟩⟩, ⟨.polynomial 71, [101, 27, 85], ⟨13, true, (172867/500000)⟩⟩, ⟨.polynomial 72, [102, 99, 29], ⟨38, true, (315111/1000000)⟩⟩, ⟨.polynomial 73, [103, 28, 41], ⟨39, true, (438147/1000000)⟩⟩, ⟨.polynomial 75, [103, 12, 81], ⟨56, true, (181211/500000)⟩⟩, ⟨.polynomial 104, [104, 11, 48], ⟨58, true, (117191/250000)⟩⟩, ⟨.polynomial 105, [12, 41, 81], ⟨89, true, (242857/500000)⟩⟩]
def state27 : List Endpoint := [⟨89, true, (242857/500000)⟩, ⟨58, true, (117191/250000)⟩, ⟨56, true, (181211/500000)⟩, ⟨39, true, (438147/1000000)⟩, ⟨38, true, (315111/1000000)⟩, ⟨13, true, (172867/500000)⟩, ⟨34, true, (45517/125000)⟩, ⟨24, true, (39597/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 106, [103, 97, 14], ⟨237, true, (9661/31250)⟩⟩, ⟨.polynomial 76, [104, 23, 46], ⟨239, true, (381589/1000000)⟩⟩, ⟨.polynomial 3, [102, 101, 20], ⟨245, true, (218171/500000)⟩⟩, ⟨.polynomial 77, [100, 23, 15], ⟨278, true, (381833/1000000)⟩⟩, ⟨.polynomial 7, [23, 94, 86], ⟨389, true, (407829/1000000)⟩⟩, ⟨.polynomial 8, [16, 92, 91], ⟨145, true, (63247/200000)⟩⟩, ⟨.polynomial 79, [93, 54, 33], ⟨149, true, (311761/1000000)⟩⟩, ⟨.polynomial 80, [93, 91, 35], ⟨156, true, (335249/1000000)⟩⟩]
def state28 : List Endpoint := [⟨156, true, (335249/1000000)⟩, ⟨149, true, (311761/1000000)⟩, ⟨145, true, (63247/200000)⟩, ⟨389, true, (407829/1000000)⟩, ⟨278, true, (381833/1000000)⟩, ⟨245, true, (218171/500000)⟩, ⟨239, true, (381589/1000000)⟩, ⟨237, true, (9661/31250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 81, [54, 35, 90], ⟨189, true, (167851/500000)⟩⟩, ⟨.polynomial 82, [19, 114, 14, 60, 83], ⟨15, true, (38593/250000)⟩⟩, ⟨.polynomial 107, [17, 109, 51, 110, 78], ⟨26, true, (2419/25000)⟩⟩, ⟨.polynomial 83, [111, 28, 20, 108, 63], ⟨269, true, (28803/200000)⟩⟩, ⟨.polynomial 13, [18, 103, 119, 107, 87], ⟨346, true, (72001/500000)⟩⟩, ⟨.polynomial 14, [23, 104, 120, 105, 88], ⟨356, true, (206113/1000000)⟩⟩, ⟨.polynomial 17, [63, 102, 23, 103, 82], ⟨489, true, (11201/100000)⟩⟩, ⟨.polynomial 18, [110, 104, 108, 9, 76], ⟨148, true, (155703/1000000)⟩⟩]
def state29 : List Endpoint := [⟨148, true, (155703/1000000)⟩, ⟨489, true, (11201/100000)⟩, ⟨356, true, (206113/1000000)⟩, ⟨346, true, (72001/500000)⟩, ⟨269, true, (28803/200000)⟩, ⟨26, true, (2419/25000)⟩, ⟨15, true, (38593/250000)⟩, ⟨189, true, (167851/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 21, [21, 9, 121, 111, 54], ⟨14, true, (71731/250000)⟩⟩, ⟨.polynomial 23, [124, 9, 19, 108, 48], ⟨16, true, (42549/250000)⟩⟩, ⟨.polynomial 108, [34, 116, 124, 17, 97], ⟨357, true, (44363/250000)⟩⟩, ⟨.polynomial 87, [62, 117, 125, 59, 98], ⟨457, true, (26959/200000)⟩⟩, ⟨.polynomial 109, [64, 107, 56, 60, 85], ⟨47, true, (19779/100000)⟩⟩, ⟨.polynomial 88, [127, 17, 34, 119, 100], ⟨578, true, (151671/1000000)⟩⟩, ⟨.polynomial 24, [26, 111, 23, 115, 81], ⟨48, true, (81219/500000)⟩⟩, ⟨.polynomial 25, [125, 8, 31, 116, 81], ⟨248, true, (122657/1000000)⟩⟩]
def state30 : List Endpoint := [⟨248, true, (122657/1000000)⟩, ⟨48, true, (81219/500000)⟩, ⟨578, true, (151671/1000000)⟩, ⟨47, true, (19779/100000)⟩, ⟨457, true, (26959/200000)⟩, ⟨357, true, (44363/250000)⟩, ⟨16, true, (42549/250000)⟩, ⟨14, true, (71731/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨248, true, (122657/1000000)⟩, ⟨48, true, (81219/500000)⟩, ⟨578, true, (151671/1000000)⟩, ⟨47, true, (19779/100000)⟩, ⟨457, true, (26959/200000)⟩, ⟨357, true, (44363/250000)⟩, ⟨16, true, (42549/250000)⟩, ⟨14, true, (71731/250000)⟩, ⟨148, true, (155703/1000000)⟩, ⟨356, true, (206113/1000000)⟩, ⟨346, true, (72001/500000)⟩, ⟨269, true, (28803/200000)⟩, ⟨26, true, (2419/25000)⟩, ⟨15, true, (38593/250000)⟩, ⟨189, true, (167851/500000)⟩, ⟨149, true, (311761/1000000)⟩, ⟨389, true, (407829/1000000)⟩, ⟨245, true, (218171/500000)⟩, ⟨239, true, (381589/1000000)⟩, ⟨89, true, (242857/500000)⟩, ⟨56, true, (181211/500000)⟩, ⟨39, true, (438147/1000000)⟩, ⟨38, true, (315111/1000000)⟩, ⟨13, true, (172867/500000)⟩, ⟨289, true, (354483/500000)⟩, ⟨249, true, (354483/500000)⟩, ⟨35, true, (361501/500000)⟩, ⟨78, true, (235491/1000000)⟩, ⟨67, true, (88211/500000)⟩, ⟨37, true, (206553/500000)⟩, ⟨456, true, (125171/500000)⟩, ⟨167, false, (74459/250000)⟩, ⟨689, true, (408643/1000000)⟩, ⟨478, true, (10799/100000)⟩, ⟨47, false, (84319/200000)⟩, ⟨179, true, (3049/25000)⟩, ⟨369, false, (311799/1000000)⟩, ⟨368, true, (129111/1000000)⟩, ⟨589, true, (140133/1000000)⟩, ⟨17, true, (38793/250000)⟩, ⟨29, true, (143053/1000000)⟩, ⟨137, false, (21429/50000)⟩, ⟨247, true, (183531/500000)⟩, ⟨25, true, (100281/250000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨37, false, (8643/15625)⟩, ⟨367, false, (111377/500000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 24, 26, 27, 28, 29, 32, 33, 34, 37, 39, 40, 42, 45, 48, 49, 50, 51, 54, 58, 59, 60, 61, 63, 64, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 110, [84, 38, 16, 80, 51], ⟨489, true, (113551/1000000)⟩⟩, ⟨.polynomial 26, [41, 16, 97, 26, 65], ⟨129, true, (67601/500000)⟩⟩, ⟨.polynomial 27, [20, 76, 26, 83, 52], ⟨279, true, (162933/1000000)⟩⟩, ⟨.polynomial 89, [28, 77, 0, 2, 57], ⟨479, true, (9793/100000)⟩⟩, ⟨.polynomial 29, [90, 101, 82, 30, 89, 17, 69], ⟨137, true, (225433/1000000)⟩⟩, ⟨.polynomial 30, [19, 17, 29, 11, 3, 100, 61], ⟨69, true, (215717/1000000)⟩⟩, ⟨.polynomial 31, [93, 101, 86, 104, 90, 26, 57], ⟨46, true, (26227/200000)⟩⟩, ⟨.polynomial 111, [30, 95, 2, 19, 46, 101, 52], ⟨126, true, (123649/1000000)⟩⟩]
def state31 : List Endpoint := [⟨126, true, (123649/1000000)⟩, ⟨46, true, (26227/200000)⟩, ⟨69, true, (215717/1000000)⟩, ⟨137, true, (225433/1000000)⟩, ⟨479, true, (9793/100000)⟩, ⟨279, true, (162933/1000000)⟩, ⟨129, true, (67601/500000)⟩, ⟨489, true, (113551/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [86, 32, 41, 6, 16, 5, 67], ⟨178, true, (12283/100000)⟩⟩, ⟨.polynomial 35, [100, 4, 97, 95, 51, 91, 70], ⟨467, true, (182449/1000000)⟩⟩, ⟨.polynomial 90, [24, 108, 29, 92, 106, 47, 46], ⟨18, true, (35439/125000)⟩⟩, ⟨.polynomial 91, [25, 105, 35, 93, 9, 48, 67], ⟨369, true, (37297/250000)⟩⟩, ⟨.polynomial 112, [25, 93, 89, 41, 108, 17, 53], ⟨59, true, (80823/500000)⟩⟩, ⟨.polynomial 38, [56, 91, 102, 20, 110, 105, 62], ⟨27, true, (112081/500000)⟩⟩, ⟨.polynomial 92, [37, 10, 110, 99, 35, 92, 48], ⟨139, true, (237307/1000000)⟩⟩, ⟨.polynomial 113, [38, 90, 0, 112, 111, 20, 81], ⟨157, true, (93047/1000000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (93047/1000000)⟩, ⟨139, true, (237307/1000000)⟩, ⟨27, true, (112081/500000)⟩, ⟨59, true, (80823/500000)⟩, ⟨369, true, (37297/250000)⟩, ⟨18, true, (35439/125000)⟩, ⟨467, true, (182449/1000000)⟩, ⟨178, true, (12283/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 93, [39, 48, 1, 111, 112, 53, 82], ⟨168, true, (115351/500000)⟩⟩, ⟨.polynomial 44, [43, 52, 30, 98, 40, 92, 69], ⟨79, true, (40933/250000)⟩⟩, ⟨.polynomial 94, [30, 11, 109], ⟨24, true, (64179/200000)⟩⟩, ⟨.polynomial 45, [5, 116, 108], ⟨25, true, (205081/500000)⟩⟩, ⟨.polynomial 95, [118, 13, 30], ⟨34, true, (368137/1000000)⟩⟩, ⟨.polynomial 114, [89, 119, 41], ⟨356, false, (183591/500000)⟩⟩, ⟨.polynomial 46, [90, 119, 27], ⟨37, false, (69019/125000)⟩⟩, ⟨.polynomial 47, [121, 29, 105], ⟨13, true, (89049/250000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (89049/250000)⟩, ⟨37, false, (69019/125000)⟩, ⟨356, false, (183591/500000)⟩, ⟨34, true, (368137/1000000)⟩, ⟨25, true, (205081/500000)⟩, ⟨24, true, (64179/200000)⟩, ⟨79, true, (40933/250000)⟩, ⟨168, true, (115351/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [122, 18, 12], ⟨39, true, (91581/200000)⟩⟩, ⟨.polynomial 96, [52, 7, 99], ⟨89, true, (492223/1000000)⟩⟩, ⟨.polynomial 53, [120, 37, 14], ⟨239, true, (386203/1000000)⟩⟩, ⟨.polynomial 55, [118, 115, 17], ⟨247, true, (368449/1000000)⟩⟩, ⟨.polynomial 97, [113, 109, 24], ⟨349, true, (232251/500000)⟩⟩, ⟨.polynomial 58, [34, 110, 104], ⟨359, true, (90863/250000)⟩⟩, ⟨.polynomial 98, [112, 76, 61], ⟨137, false, (42759/100000)⟩⟩, ⟨.polynomial 99, [0, 112, 78], ⟨139, false, (16727/31250)⟩⟩]
def state34 : List Endpoint := [⟨139, false, (16727/31250)⟩, ⟨137, false, (42759/100000)⟩, ⟨359, true, (90863/250000)⟩, ⟨349, true, (232251/500000)⟩, ⟨247, true, (368449/1000000)⟩, ⟨239, true, (386203/1000000)⟩, ⟨89, true, (492223/1000000)⟩, ⟨39, true, (91581/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 60, [36, 110, 16], ⟨145, true, (160421/500000)⟩⟩, ⟨.polynomial 100, [111, 29, 68], ⟨149, true, (31289/100000)⟩⟩, ⟨.polynomial 61, [25, 69, 108], ⟨189, true, (33779/100000)⟩⟩, ⟨.polynomial 64, [21, 90], ⟨29, true, (149063/1000000)⟩⟩, ⟨.polynomial 65, [12, 13], ⟨17, true, (163943/1000000)⟩⟩, ⟨.polynomial 101, [7, 87], ⟨589, true, (1423/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [111, 129, 31, 50, 60, 131, 122], ⟨368, true, (8123/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [107, 48, 59, 137, 15, 52], ⟨16, true, (34877/200000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (34877/200000)⟩, ⟨368, true, (8123/62500)⟩, ⟨589, true, (1423/10000)⟩, ⟨17, true, (163943/1000000)⟩, ⟨29, true, (149063/1000000)⟩, ⟨189, true, (33779/100000)⟩, ⟨149, true, (31289/100000)⟩, ⟨145, true, (160421/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [108, 49, 60, 138, 15, 27], ⟨69, true, (110009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [109, 50, 61, 139, 107, 11], ⟨369, false, (74549/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,1, false⟩, [110, 47, 139, 71, 49, 128, 91], ⟨147, false, (55187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [110, 125, 3, 141, 111, 56], ⟨56, false, (521133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [111, 126, 4, 142, 23, 130], ⟨346, true, (144673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [112, 127, 5, 143, 46, 129, 53], ⟨468, true, (1799/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [113, 128, 6, 144, 28, 127, 81], ⟨679, true, (1097/10000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [112, 51, 144, 50, 143, 13, 124], ⟨179, true, (122637/1000000)⟩⟩]
def state36 : List Endpoint := [⟨179, true, (122637/1000000)⟩, ⟨679, true, (1097/10000)⟩, ⟨468, true, (1799/15625)⟩, ⟨346, true, (144673/1000000)⟩, ⟨56, false, (521133/1000000)⟩, ⟨147, false, (55187/250000)⟩, ⟨369, false, (74549/250000)⟩, ⟨69, true, (110009/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨179, true, (122637/1000000)⟩, ⟨679, true, (1097/10000)⟩, ⟨468, true, (1799/15625)⟩, ⟨346, true, (144673/1000000)⟩, ⟨56, false, (521133/1000000)⟩, ⟨147, false, (55187/250000)⟩, ⟨369, false, (74549/250000)⟩, ⟨69, true, (110009/500000)⟩, ⟨16, true, (34877/200000)⟩, ⟨368, true, (8123/62500)⟩, ⟨589, true, (1423/10000)⟩, ⟨17, true, (163943/1000000)⟩, ⟨29, true, (149063/1000000)⟩, ⟨189, true, (33779/100000)⟩, ⟨149, true, (31289/100000)⟩, ⟨145, true, (160421/500000)⟩, ⟨139, false, (16727/31250)⟩, ⟨137, false, (42759/100000)⟩, ⟨349, true, (232251/500000)⟩, ⟨247, true, (368449/1000000)⟩, ⟨239, true, (386203/1000000)⟩, ⟨89, true, (492223/1000000)⟩, ⟨13, true, (89049/250000)⟩, ⟨37, false, (69019/125000)⟩, ⟨356, false, (183591/500000)⟩, ⟨34, true, (368137/1000000)⟩, ⟨25, true, (205081/500000)⟩, ⟨24, true, (64179/200000)⟩, ⟨79, true, (40933/250000)⟩, ⟨168, true, (115351/500000)⟩, ⟨157, true, (93047/1000000)⟩, ⟨59, true, (80823/500000)⟩, ⟨369, true, (37297/250000)⟩, ⟨18, true, (35439/125000)⟩, ⟨467, true, (182449/1000000)⟩, ⟨178, true, (12283/100000)⟩, ⟨126, true, (123649/1000000)⟩, ⟨46, true, (26227/200000)⟩, ⟨479, true, (9793/100000)⟩, ⟨279, true, (162933/1000000)⟩, ⟨489, true, (113551/1000000)⟩, ⟨248, true, (122657/1000000)⟩, ⟨48, true, (81219/500000)⟩, ⟨578, true, (151671/1000000)⟩, ⟨47, true, (19779/100000)⟩, ⟨457, true, (26959/200000)⟩, ⟨356, true, (206113/1000000)⟩, ⟨15, true, (38593/250000)⟩, ⟨389, true, (407829/1000000)⟩, ⟨245, true, (218171/500000)⟩, ⟨56, true, (181211/500000)⟩, ⟨289, true, (354483/500000)⟩, ⟨249, true, (354483/500000)⟩, ⟨35, true, (361501/500000)⟩, ⟨67, true, (88211/500000)⟩, ⟨456, true, (125171/500000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 44, 45, 47, 48, 49, 50, 51, 52, 57, 61, 64, 65, 68, 72, 73, 74, 76, 78, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [4, 86, 54, 107, 75, 37], ⟨47, false, (420327/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [5, 87, 55, 108, 109, 25], ⟨367, false, (219533/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [6, 88, 56, 109, 44, 92, 4], ⟨478, true, (54671/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 95, 39, 107, 55, 21, 17], ⟨469, true, (82623/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 96, 40, 108, 55, 52, 17], ⟨689, true, (103913/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [75, 60, 105, 106, 32, 31], ⟨26, true, (98533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [62, 40, 104, 107, 58, 45], ⟨269, true, (18013/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [63, 41, 105, 108, 74, 12], ⟨167, false, (14849/50000)⟩⟩]
def state37 : List Endpoint := [⟨167, false, (14849/50000)⟩, ⟨269, true, (18013/125000)⟩, ⟨26, true, (98533/1000000)⟩, ⟨689, true, (103913/250000)⟩, ⟨469, true, (82623/200000)⟩, ⟨478, true, (54671/500000)⟩, ⟨367, false, (219533/1000000)⟩, ⟨47, false, (420327/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [77, 4, 1, 109, 49, 59], ⟨268, true, (24243/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [78, 47, 48, 28, 112, 103, 57], ⟨378, true, (113769/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [74, 5, 3, 1, 59, 100, 99], ⟨456, true, (6463/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [71, 95, 102, 1, 31, 62], ⟨279, true, (163623/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 42, 100, 57, 37, 65, 34], ⟨37, true, (42601/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 43, 101, 58, 50, 63, 21], ⟨67, true, (92661/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [73, 44, 102, 59, 17, 60, 106], ⟨367, true, (123379/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 15, 53, 103, 57, 48, 36], ⟨78, true, (254197/1000000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (254197/1000000)⟩, ⟨367, true, (123379/1000000)⟩, ⟨67, true, (92661/500000)⟩, ⟨37, true, (42601/100000)⟩, ⟨279, true, (163623/1000000)⟩, ⟨456, true, (6463/25000)⟩, ⟨378, true, (113769/500000)⟩, ⟨268, true, (24243/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 16, 54, 104, 18, 45, 11], ⟨678, true, (99929/500000)⟩⟩, ⟨.polynomial 0, [2, 103], ⟨35, true, (723229/1000000)⟩⟩, ⟨.polynomial 68, [116, 19], ⟨249, true, (14191/20000)⟩⟩, ⟨.polynomial 69, [117, 20], ⟨289, true, (14191/20000)⟩⟩, ⟨.polynomial 102, [14, 57, 121], ⟨24, true, (80667/250000)⟩⟩, ⟨.polynomial 103, [129, 58, 24], ⟨34, true, (46101/125000)⟩⟩, ⟨.polynomial 115, [100, 9, 129], ⟨357, false, (151797/500000)⟩⟩, ⟨.polynomial 71, [131, 31, 115], ⟨13, true, (72077/200000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (72077/200000)⟩, ⟨357, false, (151797/500000)⟩, ⟨34, true, (46101/125000)⟩, ⟨24, true, (80667/250000)⟩, ⟨289, true, (14191/20000)⟩, ⟨249, true, (14191/20000)⟩, ⟨35, true, (723229/1000000)⟩, ⟨678, true, (99929/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨13, true, (72077/200000)⟩, ⟨357, false, (151797/500000)⟩, ⟨34, true, (46101/125000)⟩, ⟨24, true, (80667/250000)⟩, ⟨289, true, (14191/20000)⟩, ⟨249, true, (14191/20000)⟩, ⟨35, true, (723229/1000000)⟩, ⟨678, true, (99929/500000)⟩, ⟨78, true, (254197/1000000)⟩, ⟨367, true, (123379/1000000)⟩, ⟨67, true, (92661/500000)⟩, ⟨37, true, (42601/100000)⟩, ⟨279, true, (163623/1000000)⟩, ⟨456, true, (6463/25000)⟩, ⟨378, true, (113769/500000)⟩, ⟨268, true, (24243/250000)⟩, ⟨167, false, (14849/50000)⟩, ⟨269, true, (18013/125000)⟩, ⟨689, true, (103913/250000)⟩, ⟨478, true, (54671/500000)⟩, ⟨367, false, (219533/1000000)⟩, ⟨47, false, (420327/1000000)⟩, ⟨179, true, (122637/1000000)⟩, ⟨468, true, (1799/15625)⟩, ⟨369, false, (74549/250000)⟩, ⟨69, true, (110009/500000)⟩, ⟨368, true, (8123/62500)⟩, ⟨589, true, (1423/10000)⟩, ⟨17, true, (163943/1000000)⟩, ⟨29, true, (149063/1000000)⟩, ⟨145, true, (160421/500000)⟩, ⟨139, false, (16727/31250)⟩, ⟨137, false, (42759/100000)⟩, ⟨247, true, (368449/1000000)⟩, ⟨37, false, (69019/125000)⟩, ⟨25, true, (205081/500000)⟩, ⟨79, true, (40933/250000)⟩, ⟨59, true, (80823/500000)⟩, ⟨369, true, (37297/250000)⟩, ⟨178, true, (12283/100000)⟩, ⟨479, true, (9793/100000)⟩, ⟨489, true, (113551/1000000)⟩, ⟨248, true, (122657/1000000)⟩, ⟨578, true, (151671/1000000)⟩, ⟨47, true, (19779/100000)⟩, ⟨15, true, (38593/250000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 26, 30, 31, 33, 34, 35, 36, 39, 40, 41, 43, 47, 50, 52, 55, 56, 59, 62, 64, 65, 67, 68, 71, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 72, [98, 95, 26], ⟨38, true, (4937/15625)⟩⟩, ⟨.polynomial 73, [99, 26, 39], ⟨39, true, (231103/500000)⟩⟩, ⟨.polynomial 75, [99, 12, 78], ⟨56, true, (185661/500000)⟩⟩, ⟨.polynomial 104, [100, 11, 46], ⟨58, true, (124717/250000)⟩⟩, ⟨.polynomial 105, [12, 40, 78], ⟨89, true, (510929/1000000)⟩⟩, ⟨.polynomial 106, [99, 93, 14], ⟨237, true, (309379/1000000)⟩⟩, ⟨.polynomial 76, [100, 23, 44], ⟨239, true, (96573/250000)⟩⟩, ⟨.polynomial 3, [98, 97, 20], ⟨245, true, (11113/25000)⟩⟩]
def state40 : List Endpoint := [⟨245, true, (11113/25000)⟩, ⟨239, true, (96573/250000)⟩, ⟨237, true, (309379/1000000)⟩, ⟨89, true, (510929/1000000)⟩, ⟨58, true, (124717/250000)⟩, ⟨56, true, (185661/500000)⟩, ⟨39, true, (231103/500000)⟩, ⟨38, true, (4937/15625)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 77, [96, 23, 15], ⟨278, true, (38983/100000)⟩⟩, ⟨.polynomial 7, [23, 90, 83], ⟨389, true, (206769/500000)⟩⟩, ⟨.polynomial 79, [88, 50, 32], ⟨149, true, (313567/1000000)⟩⟩, ⟨.polynomial 81, [50, 33, 85], ⟨189, true, (338467/1000000)⟩⟩, ⟨.polynomial 116, [12, 9, 110, 57, 80], ⟨16, true, (180129/1000000)⟩⟩, ⟨.polynomial 82, [19, 109, 13, 50, 79], ⟨15, true, (165127/1000000)⟩⟩, ⟨.polynomial 117, [112, 51, 12, 11, 82], ⟨69, true, (226913/1000000)⟩⟩, ⟨.polynomial 107, [18, 105, 50, 106, 75], ⟨26, true, (24693/250000)⟩⟩]
def state41 : List Endpoint := [⟨26, true, (24693/250000)⟩, ⟨69, true, (226913/1000000)⟩, ⟨15, true, (165127/1000000)⟩, ⟨16, true, (180129/1000000)⟩, ⟨189, true, (338467/1000000)⟩, ⟨149, true, (313567/1000000)⟩, ⟨389, true, (206769/500000)⟩, ⟨278, true, (38983/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 83, [107, 28, 21, 104, 62], ⟨269, true, (28863/200000)⟩⟩, ⟨.polynomial 84, [108, 21, 59, 0, 76], ⟨268, true, (19413/200000)⟩⟩, ⟨.polynomial 13, [20, 100, 116, 104, 85], ⟨346, true, (28957/200000)⟩⟩, ⟨.polynomial 14, [25, 101, 117, 102, 86], ⟨356, true, (206151/1000000)⟩⟩, ⟨.polynomial 18, [106, 100, 104, 50, 73], ⟨148, true, (156587/1000000)⟩⟩, ⟨.polynomial 21, [21, 10, 117, 107, 52], ⟨14, true, (74301/250000)⟩⟩, ⟨.polynomial 108, [33, 111, 119, 16, 23], ⟨27, true, (225271/1000000)⟩⟩, ⟨.polynomial 108, [34, 112, 120, 17, 94], ⟨357, true, (180679/1000000)⟩⟩]
def state42 : List Endpoint := [⟨357, true, (180679/1000000)⟩, ⟨27, true, (225271/1000000)⟩, ⟨14, true, (74301/250000)⟩, ⟨148, true, (156587/1000000)⟩, ⟨356, true, (206151/1000000)⟩, ⟨346, true, (28957/200000)⟩, ⟨268, true, (19413/200000)⟩, ⟨269, true, (28863/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 87, [68, 113, 121, 57, 95], ⟨457, true, (1739/12500)⟩⟩, ⟨.polynomial 109, [2, 103, 53, 58, 82], ⟨47, true, (209073/1000000)⟩⟩, ⟨.polynomial 88, [123, 17, 34, 115, 97], ⟨578, true, (19779/125000)⟩⟩, ⟨.polynomial 24, [26, 107, 23, 111, 78], ⟨48, true, (84427/500000)⟩⟩, ⟨.polynomial 25, [121, 69, 32, 112, 78], ⟨248, true, (4919/40000)⟩⟩, ⟨.polynomial 110, [113, 56, 19, 109, 80], ⟨489, true, (115183/1000000)⟩⟩, ⟨.polynomial 26, [59, 19, 126, 35, 94], ⟨129, true, (137889/1000000)⟩⟩, ⟨.polynomial 27, [24, 105, 35, 112, 81], ⟨279, true, (163723/1000000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (163723/1000000)⟩, ⟨129, true, (137889/1000000)⟩, ⟨489, true, (115183/1000000)⟩, ⟨248, true, (4919/40000)⟩, ⟨48, true, (84427/500000)⟩, ⟨578, true, (19779/125000)⟩, ⟨47, true, (209073/1000000)⟩, ⟨457, true, (1739/12500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 89, [37, 106, 0, 2, 86], ⟨479, true, (98407/1000000)⟩⟩, ⟨.polynomial 29, [119, 130, 111, 39, 118, 19, 98], ⟨137, true, (7179/31250)⟩⟩, ⟨.polynomial 118, [57, 69, 129, 26, 6, 124, 92], ⟨46, true, (13317/100000)⟩⟩, ⟨.polynomial 111, [35, 123, 1, 19, 63, 129, 69], ⟨126, true, (2022/15625)⟩⟩, ⟨.polynomial 33, [114, 40, 55, 5, 15, 4, 95], ⟨178, true, (30939/250000)⟩⟩, ⟨.polynomial 35, [128, 3, 125, 123, 70, 119, 98], ⟨467, true, (91701/500000)⟩⟩, ⟨.polynomial 90, [26, 136, 33, 120, 134, 64, 62], ⟨18, true, (305439/1000000)⟩⟩, ⟨.polynomial 91, [27, 133, 43, 121, 8, 65, 95], ⟨369, true, (150199/1000000)⟩⟩]
def state44 : List Endpoint := [⟨369, true, (150199/1000000)⟩, ⟨18, true, (305439/1000000)⟩, ⟨467, true, (91701/500000)⟩, ⟨178, true, (30939/250000)⟩, ⟨126, true, (2022/15625)⟩, ⟨46, true, (13317/100000)⟩, ⟨137, true, (7179/31250)⟩, ⟨479, true, (98407/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨369, true, (150199/1000000)⟩, ⟨18, true, (305439/1000000)⟩, ⟨467, true, (91701/500000)⟩, ⟨178, true, (30939/250000)⟩, ⟨126, true, (2022/15625)⟩, ⟨46, true, (13317/100000)⟩, ⟨479, true, (98407/1000000)⟩, ⟨279, true, (163723/1000000)⟩, ⟨489, true, (115183/1000000)⟩, ⟨248, true, (4919/40000)⟩, ⟨48, true, (84427/500000)⟩, ⟨578, true, (19779/125000)⟩, ⟨47, true, (209073/1000000)⟩, ⟨457, true, (1739/12500)⟩, ⟨357, true, (180679/1000000)⟩, ⟨14, true, (74301/250000)⟩, ⟨148, true, (156587/1000000)⟩, ⟨356, true, (206151/1000000)⟩, ⟨346, true, (28957/200000)⟩, ⟨268, true, (19413/200000)⟩, ⟨269, true, (28863/200000)⟩, ⟨26, true, (24693/250000)⟩, ⟨69, true, (226913/1000000)⟩, ⟨15, true, (165127/1000000)⟩, ⟨16, true, (180129/1000000)⟩, ⟨389, true, (206769/500000)⟩, ⟨245, true, (11113/25000)⟩, ⟨56, true, (185661/500000)⟩, ⟨39, true, (231103/500000)⟩, ⟨38, true, (4937/15625)⟩, ⟨13, true, (72077/200000)⟩, ⟨289, true, (14191/20000)⟩, ⟨249, true, (14191/20000)⟩, ⟨35, true, (723229/1000000)⟩, ⟨78, true, (254197/1000000)⟩, ⟨67, true, (92661/500000)⟩, ⟨37, true, (42601/100000)⟩, ⟨456, true, (6463/25000)⟩, ⟨167, false, (14849/50000)⟩, ⟨689, true, (103913/250000)⟩, ⟨367, false, (219533/1000000)⟩, ⟨47, false, (420327/1000000)⟩, ⟨179, true, (122637/1000000)⟩, ⟨368, true, (8123/62500)⟩, ⟨137, false, (42759/100000)⟩, ⟨25, true, (205081/500000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨25, false, (119986722669/200000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (528058413179/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 37, 38, 39, 40, 44, 45, 46, 48, 50, 51, 53, 56, 58, 60, 61, 62, 66, 72, 75, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 112, [23, 81, 77, 36, 96, 14, 44], ⟨59, true, (41967/250000)⟩⟩, ⟨.polynomial 38, [46, 79, 90, 16, 98, 93, 50], ⟨27, true, (113861/500000)⟩⟩, ⟨.polynomial 92, [32, 8, 98, 87, 30, 80, 43], ⟨139, true, (247169/1000000)⟩⟩, ⟨.polynomial 113, [33, 78, 0, 100, 99, 17, 69], ⟨157, true, (96441/1000000)⟩⟩, ⟨.polynomial 93, [34, 43, 1, 99, 100, 47, 70], ⟨168, true, (243213/1000000)⟩⟩, ⟨.polynomial 44, [38, 47, 28, 86, 35, 80, 57], ⟨79, true, (167233/1000000)⟩⟩, ⟨.polynomial 94, [27, 11, 97], ⟨24, true, (162471/500000)⟩⟩, ⟨.polynomial 45, [5, 104, 96], ⟨25, true, (206861/500000)⟩⟩]
def state45 : List Endpoint := [⟨25, true, (206861/500000)⟩, ⟨24, true, (162471/500000)⟩, ⟨79, true, (167233/1000000)⟩, ⟨168, true, (243213/1000000)⟩, ⟨157, true, (96441/1000000)⟩, ⟨139, true, (247169/1000000)⟩, ⟨27, true, (113861/500000)⟩, ⟨59, true, (41967/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 95, [106, 13, 26], ⟨34, true, (74191/200000)⟩⟩, ⟨.polynomial 114, [77, 107, 36], ⟨356, false, (179141/500000)⟩⟩, ⟨.polynomial 46, [78, 107, 24], ⟨37, false, (21957/40000)⟩⟩, ⟨.polynomial 47, [109, 35, 93], ⟨13, true, (366129/1000000)⟩⟩, ⟨.polynomial 48, [110, 34, 12], ⟨39, true, (14691/31250)⟩⟩, ⟨.polynomial 49, [25, 110, 26], ⟨45, true, (441193/1000000)⟩⟩, ⟨.polynomial 119, [111, 48, 25], ⟨58, true, (505429/1000000)⟩⟩, ⟨.polynomial 53, [109, 35, 15], ⟨239, true, (193757/500000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (193757/500000)⟩, ⟨58, true, (505429/1000000)⟩, ⟨45, true, (441193/1000000)⟩, ⟨39, true, (14691/31250)⟩, ⟨13, true, (366129/1000000)⟩, ⟨37, false, (21957/40000)⟩, ⟨356, false, (179141/500000)⟩, ⟨34, true, (74191/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 55, [107, 104, 18], ⟨247, true, (184701/500000)⟩⟩, ⟨.polynomial 97, [102, 98, 23], ⟨349, true, (464979/1000000)⟩⟩, ⟨.polynomial 58, [32, 99, 93], ⟨359, true, (366679/1000000)⟩⟩, ⟨.polynomial 98, [101, 59, 57], ⟨137, false, (423513/1000000)⟩⟩, ⟨.polynomial 99, [0, 101, 67], ⟨139, false, (531187/1000000)⟩⟩, ⟨.polynomial 60, [34, 99, 17], ⟨145, true, (328561/1000000)⟩⟩, ⟨.polynomial 100, [100, 28, 64], ⟨149, true, (78511/250000)⟩⟩, ⟨.polynomial 61, [26, 65, 97], ⟨189, true, (339393/1000000)⟩⟩]
def state47 : List Endpoint := [⟨189, true, (339393/1000000)⟩, ⟨149, true, (78511/250000)⟩, ⟨145, true, (328561/1000000)⟩, ⟨139, false, (531187/1000000)⟩, ⟨137, false, (423513/1000000)⟩, ⟨359, true, (366679/1000000)⟩, ⟨349, true, (464979/1000000)⟩, ⟨247, true, (184701/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [22, 79], ⟨29, true, (151431/1000000)⟩⟩, ⟨.polynomial 65, [13, 14], ⟨17, true, (16967/100000)⟩⟩, ⟨.polynomial 101, [7, 76], ⟨589, true, (143563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [100, 118, 32, 48, 56, 120, 111], ⟨368, true, (130111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [100, 117, 125, 26, 38, 37, 108], ⟨478, true, (21881/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [99, 48, 124, 50, 41, 12, 0], ⟨467, true, (185333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [98, 47, 57, 128, 18, 53], ⟨16, true, (91969/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [99, 48, 58, 129, 18, 30], ⟨69, true, (115593/500000)⟩⟩]
def state48 : List Endpoint := [⟨69, true, (115593/500000)⟩, ⟨16, true, (91969/500000)⟩, ⟨467, true, (185333/1000000)⟩, ⟨478, true, (21881/200000)⟩, ⟨368, true, (130111/1000000)⟩, ⟨589, true, (143563/1000000)⟩, ⟨17, true, (16967/100000)⟩, ⟨29, true, (151431/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [100, 49, 59, 130, 98, 13], ⟨369, false, (36201/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, true⟩, [101, 47, 130, 69, 24, 98], ⟨47, false, (837/2000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,1, false⟩, [102, 48, 131, 70, 49, 120, 83], ⟨147, false, (43077/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [102, 117, 4, 133, 103, 58], ⟨56, false, (519331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [103, 118, 5, 134, 27, 122], ⟨346, true, (29029/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [104, 119, 6, 135, 47, 121, 53], ⟨468, true, (116359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [105, 120, 7, 136, 32, 119, 80], ⟨679, true, (69/625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [104, 52, 136, 51, 135, 16, 116], ⟨179, true, (15349/125000)⟩⟩]
def state49 : List Endpoint := [⟨179, true, (15349/125000)⟩, ⟨679, true, (69/625)⟩, ⟨468, true, (116359/1000000)⟩, ⟨346, true, (29029/200000)⟩, ⟨56, false, (519331/1000000)⟩, ⟨147, false, (43077/200000)⟩, ⟨47, false, (837/2000)⟩, ⟨369, false, (36201/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [4, 116, 75, 137, 138, 30], ⟨367, false, (213309/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 117, 76, 138, 51, 121, 3], ⟨478, true, (55383/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [103, 124, 46, 136, 74, 24, 19], ⟨469, true, (41559/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [104, 125, 47, 137, 74, 68, 19], ⟨689, true, (418769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [104, 81, 134, 135, 37, 36], ⟨26, true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [91, 15, 133, 136, 77, 52], ⟨269, true, (144331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [92, 16, 134, 137, 103, 11], ⟨167, false, (148047/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [106, 4, 1, 138, 56, 78], ⟨268, true, (97121/1000000)⟩⟩]
def state50 : List Endpoint := [⟨268, true, (97121/1000000)⟩, ⟨167, false, (148047/500000)⟩, ⟨269, true, (144331/1000000)⟩, ⟨26, true, (99559/1000000)⟩, ⟨689, true, (418769/1000000)⟩, ⟨469, true, (41559/100000)⟩, ⟨478, true, (55383/500000)⟩, ⟨367, false, (213309/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨268, true, (97121/1000000)⟩, ⟨167, false, (148047/500000)⟩, ⟨269, true, (144331/1000000)⟩, ⟨26, true, (99559/1000000)⟩, ⟨689, true, (418769/1000000)⟩, ⟨478, true, (55383/500000)⟩, ⟨367, false, (213309/1000000)⟩, ⟨179, true, (15349/125000)⟩, ⟨679, true, (69/625)⟩, ⟨468, true, (116359/1000000)⟩, ⟨346, true, (29029/200000)⟩, ⟨47, false, (837/2000)⟩, ⟨369, false, (36201/125000)⟩, ⟨69, true, (115593/500000)⟩, ⟨16, true, (91969/500000)⟩, ⟨467, true, (185333/1000000)⟩, ⟨368, true, (130111/1000000)⟩, ⟨589, true, (143563/1000000)⟩, ⟨17, true, (16967/100000)⟩, ⟨29, true, (151431/1000000)⟩, ⟨145, true, (328561/1000000)⟩, ⟨139, false, (531187/1000000)⟩, ⟨137, false, (423513/1000000)⟩, ⟨247, true, (184701/500000)⟩, ⟨239, true, (193757/500000)⟩, ⟨58, true, (505429/1000000)⟩, ⟨45, true, (441193/1000000)⟩, ⟨13, true, (366129/1000000)⟩, ⟨37, false, (21957/40000)⟩, ⟨34, true, (74191/200000)⟩, ⟨25, true, (206861/500000)⟩, ⟨79, true, (167233/1000000)⟩, ⟨168, true, (243213/1000000)⟩, ⟨157, true, (96441/1000000)⟩, ⟨59, true, (41967/250000)⟩, ⟨369, true, (150199/1000000)⟩, ⟨18, true, (305439/1000000)⟩, ⟨178, true, (30939/250000)⟩, ⟨46, true, (13317/100000)⟩, ⟨479, true, (98407/1000000)⟩, ⟨279, true, (163723/1000000)⟩, ⟨489, true, (115183/1000000)⟩, ⟨248, true, (4919/40000)⟩, ⟨48, true, (84427/500000)⟩, ⟨578, true, (19779/125000)⟩, ⟨47, true, (209073/1000000)⟩, ⟨457, true, (1739/12500)⟩, ⟨356, true, (206151/1000000)⟩, ⟨15, true, (165127/1000000)⟩, ⟨389, true, (206769/500000)⟩, ⟨245, true, (11113/25000)⟩, ⟨56, true, (185661/500000)⟩, ⟨289, true, (14191/20000)⟩, ⟨35, true, (723229/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 31, 32, 33, 34, 36, 37, 39, 40, 42, 43, 44, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 65, 71, 73, 74, 75, 79, 81, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 145, 146, 147] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 39, 40, 23, 99, 91, 49], ⟨378, true, (57583/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [63, 5, 3, 1, 51, 88, 87], ⟨456, true, (263733/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [60, 83, 90, 1, 26, 54], ⟨279, true, (81953/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 36, 88, 49, 32, 56, 30], ⟨37, true, (216437/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 37, 89, 50, 42, 55, 18], ⟨67, true, (95533/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [62, 38, 90, 51, 48, 30, 41], ⟨78, true, (53711/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [63, 39, 91, 52, 16, 53, 95], ⟨367, true, (7739/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 14, 46, 92, 16, 39, 11], ⟨678, true, (203977/1000000)⟩⟩]
def state51 : List Endpoint := [⟨678, true, (203977/1000000)⟩, ⟨367, true, (7739/62500)⟩, ⟨78, true, (53711/200000)⟩, ⟨67, true, (95533/500000)⟩, ⟨37, true, (216437/500000)⟩, ⟨279, true, (81953/500000)⟩, ⟨456, true, (263733/1000000)⟩, ⟨378, true, (57583/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 0, [1, 91], ⟨35, true, (361837/500000)⟩⟩, ⟨.polynomial 68, [104, 17], ⟨249, true, (2841/4000)⟩⟩, ⟨.polynomial 69, [105, 18], ⟨289, true, (2841/4000)⟩⟩, ⟨.polynomial 102, [14, 49, 109], ⟨24, true, (325729/1000000)⟩⟩, ⟨.polynomial 103, [116, 50, 22], ⟨34, true, (74263/200000)⟩⟩, ⟨.polynomial 115, [89, 9, 116], ⟨357, false, (29673/100000)⟩⟩, ⟨.polynomial 71, [118, 28, 103], ⟨13, true, (184969/500000)⟩⟩, ⟨.polynomial 72, [119, 116, 31], ⟨38, true, (316111/1000000)⟩⟩]
def state52 : List Endpoint := [⟨38, true, (316111/1000000)⟩, ⟨13, true, (184969/500000)⟩, ⟨357, false, (29673/100000)⟩, ⟨34, true, (74263/200000)⟩, ⟨24, true, (325729/1000000)⟩, ⟨289, true, (2841/4000)⟩, ⟨249, true, (2841/4000)⟩, ⟨35, true, (361837/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 73, [120, 29, 51], ⟨39, true, (94877/200000)⟩⟩, ⟨.polynomial 75, [120, 12, 100], ⟨56, true, (188533/500000)⟩⟩, ⟨.polynomial 104, [121, 12, 62], ⟨58, true, (519787/1000000)⟩⟩, ⟨.polynomial 105, [13, 50, 100], ⟨89, true, (132197/250000)⟩⟩, ⟨.polynomial 106, [120, 115, 13], ⟨237, true, (4841/15625)⟩⟩, ⟨.polynomial 76, [121, 23, 56], ⟨239, true, (38753/100000)⟩⟩, ⟨.polynomial 3, [120, 119, 20], ⟨245, true, (449733/1000000)⟩⟩, ⟨.polynomial 4, [121, 118, 38], ⟨247, true, (371333/1000000)⟩⟩]
def state53 : List Endpoint := [⟨247, true, (371333/1000000)⟩, ⟨245, true, (449733/1000000)⟩, ⟨239, true, (38753/100000)⟩, ⟨237, true, (4841/15625)⟩, ⟨89, true, (132197/250000)⟩, ⟨58, true, (519787/1000000)⟩, ⟨56, true, (188533/500000)⟩, ⟨39, true, (94877/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 77, [119, 24, 16], ⟨278, true, (197049/500000)⟩⟩, ⟨.polynomial 7, [24, 113, 106], ⟨389, true, (104083/250000)⟩⟩, ⟨.polynomial 79, [111, 65, 33], ⟨149, true, (314199/1000000)⟩⟩, ⟨.polynomial 81, [64, 34, 108], ⟨189, true, (84887/250000)⟩⟩, ⟨.polynomial 116, [13, 10, 132, 76, 104], ⟨16, true, (188241/1000000)⟩⟩, ⟨.polynomial 82, [20, 131, 14, 63, 103], ⟨15, true, (85121/500000)⟩⟩, ⟨.polynomial 117, [134, 64, 13, 12, 106], ⟨69, true, (236427/1000000)⟩⟩, ⟨.polynomial 107, [19, 128, 61, 129, 99], ⟨26, true, (19933/200000)⟩⟩]
def state54 : List Endpoint := [⟨26, true, (19933/200000)⟩, ⟨69, true, (236427/1000000)⟩, ⟨15, true, (85121/500000)⟩, ⟨16, true, (188241/1000000)⟩, ⟨189, true, (84887/250000)⟩, ⟨149, true, (314199/1000000)⟩, ⟨389, true, (104083/250000)⟩, ⟨278, true, (197049/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨26, true, (19933/200000)⟩, ⟨69, true, (236427/1000000)⟩, ⟨15, true, (85121/500000)⟩, ⟨16, true, (188241/1000000)⟩, ⟨189, true, (84887/250000)⟩, ⟨149, true, (314199/1000000)⟩, ⟨389, true, (104083/250000)⟩, ⟨278, true, (197049/500000)⟩, ⟨247, true, (371333/1000000)⟩, ⟨245, true, (449733/1000000)⟩, ⟨239, true, (38753/100000)⟩, ⟨237, true, (4841/15625)⟩, ⟨89, true, (132197/250000)⟩, ⟨58, true, (519787/1000000)⟩, ⟨56, true, (188533/500000)⟩, ⟨39, true, (94877/200000)⟩, ⟨38, true, (316111/1000000)⟩, ⟨13, true, (184969/500000)⟩, ⟨357, false, (29673/100000)⟩, ⟨34, true, (74263/200000)⟩, ⟨289, true, (2841/4000)⟩, ⟨249, true, (2841/4000)⟩, ⟨35, true, (361837/500000)⟩, ⟨78, true, (53711/200000)⟩, ⟨67, true, (95533/500000)⟩, ⟨37, true, (216437/500000)⟩, ⟨279, true, (81953/500000)⟩, ⟨456, true, (263733/1000000)⟩, ⟨378, true, (57583/250000)⟩, ⟨167, false, (148047/500000)⟩, ⟨689, true, (418769/1000000)⟩, ⟨478, true, (55383/500000)⟩, ⟨367, false, (213309/1000000)⟩, ⟨179, true, (15349/125000)⟩, ⟨468, true, (116359/1000000)⟩, ⟨47, false, (837/2000)⟩, ⟨369, false, (36201/125000)⟩, ⟨368, true, (130111/1000000)⟩, ⟨589, true, (143563/1000000)⟩, ⟨17, true, (16967/100000)⟩, ⟨29, true, (151431/1000000)⟩, ⟨145, true, (328561/1000000)⟩, ⟨139, false, (531187/1000000)⟩, ⟨137, false, (423513/1000000)⟩, ⟨45, true, (441193/1000000)⟩, ⟨37, false, (21957/40000)⟩, ⟨25, true, (206861/500000)⟩, ⟨489, true, (115183/1000000)⟩, ⟨248, true, (4919/40000)⟩, ⟨47, true, (209073/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨135, false, (205651/250000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50735701073/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨345, true, (44349/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 28, 29, 30, 31, 33, 36, 37, 38, 39, 41, 43, 44, 48, 49, 50, 51, 52, 53, 54, 58, 60, 62, 73, 74, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 83, [94, 26, 21, 91, 50], ⟨269, true, (144477/1000000)⟩⟩, ⟨.polynomial 84, [95, 21, 49, 0, 64], ⟨268, true, (97217/1000000)⟩⟩, ⟨.polynomial 12, [24, 89, 18, 92, 75], ⟨358, true, (35671/200000)⟩⟩, ⟨.polynomial 13, [22, 88, 103, 92, 74], ⟨346, true, (29041/200000)⟩⟩, ⟨.polynomial 14, [26, 89, 104, 90, 75], ⟨356, true, (103113/500000)⟩⟩, ⟨.polynomial 18, [94, 88, 92, 46, 62], ⟨148, true, (158067/1000000)⟩⟩, ⟨.polynomial 120, [28, 89, 50, 3, 73], ⟨345, true, (5573/31250)⟩⟩, ⟨.polynomial 21, [24, 12, 105, 96, 49], ⟨14, true, (61113/200000)⟩⟩]
def state55 : List Endpoint := [⟨14, true, (61113/200000)⟩, ⟨345, true, (5573/31250)⟩, ⟨148, true, (158067/1000000)⟩, ⟨356, true, (103113/500000)⟩, ⟨346, true, (29041/200000)⟩, ⟨358, true, (35671/200000)⟩, ⟨268, true, (97217/1000000)⟩, ⟨269, true, (144477/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 108, [33, 100, 107, 19, 26], ⟨27, true, (232773/1000000)⟩⟩, ⟨.polynomial 108, [34, 101, 108, 20, 84], ⟨357, true, (91237/500000)⟩⟩, ⟨.polynomial 87, [59, 102, 109, 18, 85], ⟨457, true, (142601/1000000)⟩⟩, ⟨.polynomial 109, [2, 92, 50, 19, 72], ⟨47, true, (217547/1000000)⟩⟩, ⟨.polynomial 88, [111, 19, 35, 104, 87], ⟨578, true, (20351/125000)⟩⟩, ⟨.polynomial 24, [29, 96, 26, 100, 68], ⟨48, true, (173219/1000000)⟩⟩, ⟨.polynomial 25, [109, 61, 34, 101, 68], ⟨248, true, (123323/1000000)⟩⟩, ⟨.polynomial 110, [102, 53, 21, 98, 70], ⟨489, true, (14503/125000)⟩⟩]
def state56 : List Endpoint := [⟨489, true, (14503/125000)⟩, ⟨248, true, (123323/1000000)⟩, ⟨48, true, (173219/1000000)⟩, ⟨578, true, (20351/125000)⟩, ⟨47, true, (217547/1000000)⟩, ⟨457, true, (142601/1000000)⟩, ⟨357, true, (91237/500000)⟩, ⟨27, true, (232773/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 26, [56, 21, 114, 37, 84], ⟨129, true, (69497/500000)⟩⟩, ⟨.polynomial 27, [27, 94, 37, 101, 71], ⟨279, true, (164013/1000000)⟩⟩, ⟨.polynomial 89, [39, 95, 0, 2, 76], ⟨479, true, (98681/1000000)⟩⟩, ⟨.polynomial 29, [108, 118, 100, 41, 107, 21, 88], ⟨137, true, (28977/125000)⟩⟩, ⟨.polynomial 118, [54, 66, 117, 29, 6, 113, 82], ⟨46, true, (67739/500000)⟩⟩, ⟨.polynomial 111, [38, 112, 1, 21, 60, 117, 66], ⟨126, true, (13351/100000)⟩⟩, ⟨.polynomial 33, [103, 42, 53, 5, 16, 4, 85], ⟨178, true, (24907/200000)⟩⟩, ⟨.polynomial 90, [27, 123, 35, 108, 121, 60, 59], ⟨18, true, (513/1600)⟩⟩]
def state57 : List Endpoint := [⟨18, true, (513/1600)⟩, ⟨178, true, (24907/200000)⟩, ⟨126, true, (13351/100000)⟩, ⟨46, true, (67739/500000)⟩, ⟨137, true, (28977/125000)⟩, ⟨479, true, (98681/1000000)⟩, ⟨279, true, (164013/1000000)⟩, ⟨129, true, (69497/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 91, [28, 120, 44, 109, 7, 61, 84], ⟨369, true, (150627/1000000)⟩⟩, ⟨.polynomial 112, [27, 109, 105, 50, 123, 15, 68], ⟨59, true, (172509/1000000)⟩⟩, ⟨.polynomial 121, [2, 110, 30, 51, 124, 54, 92], ⟨137, true, (58183/250000)⟩⟩, ⟨.polynomial 92, [44, 8, 125, 115, 42, 108, 62], ⟨139, true, (253443/1000000)⟩⟩, ⟨.polynomial 113, [45, 106, 0, 127, 126, 18, 98], ⟨157, true, (98597/1000000)⟩⟩, ⟨.polynomial 93, [46, 59, 1, 126, 127, 66, 99], ⟨168, true, (250739/1000000)⟩⟩, ⟨.polynomial 44, [52, 63, 32, 114, 47, 108, 86], ⟨79, true, (84547/500000)⟩⟩, ⟨.polynomial 94, [31, 10, 125], ⟨24, true, (328143/1000000)⟩⟩]
def state58 : List Endpoint := [⟨24, true, (328143/1000000)⟩, ⟨79, true, (84547/500000)⟩, ⟨168, true, (250739/1000000)⟩, ⟨157, true, (98597/1000000)⟩, ⟨139, true, (253443/1000000)⟩, ⟨137, true, (58183/250000)⟩, ⟨59, true, (172509/1000000)⟩, ⟨369, true, (150627/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨24, true, (328143/1000000)⟩, ⟨79, true, (84547/500000)⟩, ⟨168, true, (250739/1000000)⟩, ⟨157, true, (98597/1000000)⟩, ⟨137, true, (58183/250000)⟩, ⟨59, true, (172509/1000000)⟩, ⟨369, true, (150627/1000000)⟩, ⟨18, true, (513/1600)⟩, ⟨178, true, (24907/200000)⟩, ⟨126, true, (13351/100000)⟩, ⟨46, true, (67739/500000)⟩, ⟨479, true, (98681/1000000)⟩, ⟨279, true, (164013/1000000)⟩, ⟨489, true, (14503/125000)⟩, ⟨248, true, (123323/1000000)⟩, ⟨48, true, (173219/1000000)⟩, ⟨578, true, (20351/125000)⟩, ⟨47, true, (217547/1000000)⟩, ⟨457, true, (142601/1000000)⟩, ⟨357, true, (91237/500000)⟩, ⟨27, true, (232773/1000000)⟩, ⟨14, true, (61113/200000)⟩, ⟨345, true, (5573/31250)⟩, ⟨148, true, (158067/1000000)⟩, ⟨356, true, (103113/500000)⟩, ⟨346, true, (29041/200000)⟩, ⟨268, true, (97217/1000000)⟩, ⟨269, true, (144477/1000000)⟩, ⟨26, true, (19933/200000)⟩, ⟨69, true, (236427/1000000)⟩, ⟨15, true, (85121/500000)⟩, ⟨16, true, (188241/1000000)⟩, ⟨389, true, (104083/250000)⟩, ⟨247, true, (371333/1000000)⟩, ⟨245, true, (449733/1000000)⟩, ⟨56, true, (188533/500000)⟩, ⟨38, true, (316111/1000000)⟩, ⟨289, true, (2841/4000)⟩, ⟨249, true, (2841/4000)⟩, ⟨35, true, (361837/500000)⟩, ⟨78, true, (53711/200000)⟩, ⟨67, true, (95533/500000)⟩, ⟨37, true, (216437/500000)⟩, ⟨456, true, (263733/1000000)⟩, ⟨167, false, (148047/500000)⟩, ⟨478, true, (55383/500000)⟩, ⟨367, false, (213309/1000000)⟩, ⟨179, true, (15349/125000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 38, 40, 41, 46, 48, 52, 53, 54, 55, 56, 57, 59, 61, 63, 64, 65, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 45, [20, 94, 87], ⟨25, true, (418773/1000000)⟩⟩, ⟨.polynomial 95, [96, 11, 26], ⟨34, true, (373683/1000000)⟩⟩, ⟨.polynomial 114, [71, 97, 37], ⟨356, false, (176269/500000)⟩⟩, ⟨.polynomial 46, [72, 97, 22], ⟨37, false, (54713/100000)⟩⟩, ⟨.polynomial 47, [99, 35, 86], ⟨13, true, (374241/1000000)⟩⟩, ⟨.polynomial 48, [100, 34, 11], ⟨39, true, (240027/500000)⟩⟩, ⟨.polynomial 49, [23, 100, 24], ⟨45, true, (113287/250000)⟩⟩, ⟨.polynomial 119, [101, 47, 23], ⟨58, true, (524363/1000000)⟩⟩]
def state59 : List Endpoint := [⟨58, true, (524363/1000000)⟩, ⟨45, true, (113287/250000)⟩, ⟨39, true, (240027/500000)⟩, ⟨13, true, (374241/1000000)⟩, ⟨37, false, (54713/100000)⟩, ⟨356, false, (176269/500000)⟩, ⟨34, true, (373683/1000000)⟩, ⟨25, true, (418773/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 53, [99, 35, 14], ⟨239, true, (48513/125000)⟩⟩, ⟨.polynomial 97, [93, 90, 20], ⟨349, true, (465253/1000000)⟩⟩, ⟨.polynomial 122, [29, 14, 13], ⟨135, true, (513803/1000000)⟩⟩, ⟨.polynomial 58, [30, 92, 86], ⟨359, true, (184237/500000)⟩⟩, ⟨.polynomial 98, [94, 58, 56], ⟨137, false, (416403/1000000)⟩⟩, ⟨.polynomial 99, [0, 94, 62], ⟨139, false, (524077/1000000)⟩⟩, ⟨.polynomial 60, [32, 92, 17], ⟨145, true, (167099/500000)⟩⟩, ⟨.polynomial 100, [93, 26, 62], ⟨149, true, (314473/1000000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (314473/1000000)⟩, ⟨145, true, (167099/500000)⟩, ⟨139, false, (524077/1000000)⟩, ⟨137, false, (416403/1000000)⟩, ⟨359, true, (184237/500000)⟩, ⟨135, true, (513803/1000000)⟩, ⟨349, true, (465253/1000000)⟩, ⟨239, true, (48513/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 61, [24, 63, 90], ⟨189, true, (340327/1000000)⟩⟩, ⟨.polynomial 64, [37, 73], ⟨29, true, (154789/1000000)⟩⟩, ⟨.polynomial 65, [13, 14], ⟨17, true, (87043/500000)⟩⟩, ⟨.polynomial 101, [7, 71], ⟨589, true, (72133/500000)⟩⟩, ⟨.polynomial 123, [42], ⟨135, false, (25677/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [94, 110, 31, 49, 57, 111, 104], ⟨368, true, (26027/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [93, 48, 114, 50, 39, 55, 67], ⟨467, true, (94199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [92, 47, 58, 118, 18, 53], ⟨16, true, (190791/1000000)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (190791/1000000)⟩, ⟨467, true, (94199/500000)⟩, ⟨368, true, (26027/200000)⟩, ⟨135, false, (25677/31250)⟩, ⟨589, true, (72133/500000)⟩, ⟨17, true, (87043/500000)⟩, ⟨29, true, (154789/1000000)⟩, ⟨189, true, (340327/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [93, 48, 59, 119, 18, 29], ⟨69, true, (4791/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [94, 49, 60, 120, 92, 13], ⟨369, false, (284097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, true⟩, [95, 45, 120, 68, 24, 92], ⟨47, false, (208343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,1, false⟩, [96, 46, 121, 69, 48, 112, 78], ⟨147, false, (211781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [96, 110, 4, 123, 97, 58], ⟨56, false, (259237/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [97, 111, 5, 124, 27, 114], ⟨346, true, (72801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [98, 112, 6, 125, 69, 19], ⟨356, true, (103653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [99, 113, 7, 126, 46, 114, 54], ⟨468, true, (58669/500000)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (58669/500000)⟩, ⟨356, true, (103653/500000)⟩, ⟨346, true, (72801/500000)⟩, ⟨56, false, (259237/500000)⟩, ⟨147, false, (211781/1000000)⟩, ⟨47, false, (208343/500000)⟩, ⟨369, false, (284097/1000000)⟩, ⟨69, true, (4791/20000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [100, 114, 8, 127, 33, 113, 79], ⟨679, true, (55369/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [99, 51, 127, 50, 126, 17, 110], ⟨179, true, (2457/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [5, 110, 75, 128, 129, 31], ⟨367, false, (104693/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [6, 111, 76, 129, 50, 115, 3], ⟨478, true, (55877/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [98, 118, 45, 127, 74, 26, 20], ⟨469, true, (52143/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [99, 119, 46, 128, 74, 69, 20], ⟨689, true, (21033/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [99, 81, 126, 127, 38, 37], ⟨26, true, (100671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [87, 16, 125, 128, 77, 51], ⟨269, true, (28899/200000)⟩⟩]
def state63 : List Endpoint := [⟨269, true, (28899/200000)⟩, ⟨26, true, (100671/1000000)⟩, ⟨689, true, (21033/50000)⟩, ⟨469, true, (52143/125000)⟩, ⟨478, true, (55877/500000)⟩, ⟨367, false, (104693/500000)⟩, ⟨179, true, (2457/20000)⟩, ⟨679, true, (55369/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [88, 17, 126, 129, 98, 12], ⟨167, false, (147749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [101, 4, 1, 130, 55, 78], ⟨268, true, (48639/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [102, 53, 54, 75, 132, 125, 74], ⟨378, true, (232253/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [98, 5, 3, 1, 77, 123, 122], ⟨456, true, (267047/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [96, 118, 125, 1, 35, 81], ⟨279, true, (164099/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [96, 48, 123, 63, 43, 84, 40], ⟨37, true, (438353/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [97, 49, 124, 64, 56, 81, 22], ⟨67, true, (97821/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [98, 50, 125, 65, 62, 39, 54], ⟨78, true, (279607/1000000)⟩⟩]
def state64 : List Endpoint := [⟨78, true, (279607/1000000)⟩, ⟨67, true, (97821/500000)⟩, ⟨37, true, (438353/1000000)⟩, ⟨279, true, (164099/1000000)⟩, ⟨456, true, (267047/1000000)⟩, ⟨378, true, (232253/1000000)⟩, ⟨268, true, (48639/500000)⟩, ⟨167, false, (147749/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨78, true, (279607/1000000)⟩, ⟨67, true, (97821/500000)⟩, ⟨37, true, (438353/1000000)⟩, ⟨279, true, (164099/1000000)⟩, ⟨456, true, (267047/1000000)⟩, ⟨378, true, (232253/1000000)⟩, ⟨268, true, (48639/500000)⟩, ⟨167, false, (147749/500000)⟩, ⟨269, true, (28899/200000)⟩, ⟨26, true, (100671/1000000)⟩, ⟨689, true, (21033/50000)⟩, ⟨478, true, (55877/500000)⟩, ⟨367, false, (104693/500000)⟩, ⟨179, true, (2457/20000)⟩, ⟨679, true, (55369/500000)⟩, ⟨468, true, (58669/500000)⟩, ⟨356, true, (103653/500000)⟩, ⟨346, true, (72801/500000)⟩, ⟨47, false, (208343/500000)⟩, ⟨369, false, (284097/1000000)⟩, ⟨69, true, (4791/20000)⟩, ⟨16, true, (190791/1000000)⟩, ⟨467, true, (94199/500000)⟩, ⟨368, true, (26027/200000)⟩, ⟨135, false, (25677/31250)⟩, ⟨589, true, (72133/500000)⟩, ⟨17, true, (87043/500000)⟩, ⟨29, true, (154789/1000000)⟩, ⟨145, true, (167099/500000)⟩, ⟨139, false, (524077/1000000)⟩, ⟨137, false, (416403/1000000)⟩, ⟨135, true, (513803/1000000)⟩, ⟨45, true, (113287/250000)⟩, ⟨37, false, (54713/100000)⟩, ⟨25, true, (418773/1000000)⟩, ⟨79, true, (84547/500000)⟩, ⟨168, true, (250739/1000000)⟩, ⟨157, true, (98597/1000000)⟩, ⟨59, true, (172509/1000000)⟩, ⟨369, true, (150627/1000000)⟩, ⟨178, true, (24907/200000)⟩, ⟨46, true, (67739/500000)⟩, ⟨479, true, (98681/1000000)⟩, ⟨489, true, (14503/125000)⟩, ⟨248, true, (123323/1000000)⟩, ⟨578, true, (20351/125000)⟩, ⟨47, true, (217547/1000000)⟩, ⟨457, true, (142601/1000000)⟩, ⟨345, true, (5573/31250)⟩, ⟨15, true, (85121/500000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨345, false, (9696382029/20000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨58, false, (818623176299/1000000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨34, false, (172938915933/250000000000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 37, 41, 44, 47, 49, 50, 51, 53, 54, 56, 58, 59, 61, 62, 64, 65, 66, 70, 78, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [53, 37, 80, 47, 17, 16, 84], ⟨367, true, (124349/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 14, 43, 81, 16, 37, 11], ⟨678, true, (12913/62500)⟩⟩, ⟨.polynomial 0, [1, 80], ⟨35, true, (724199/1000000)⟩⟩, ⟨.polynomial 68, [91, 17], ⟨249, true, (177647/250000)⟩⟩, ⟨.polynomial 69, [92, 18], ⟨289, true, (177647/250000)⟩⟩, ⟨.polynomial 102, [14, 46, 96], ⟨24, true, (329149/1000000)⟩⟩, ⟨.polynomial 103, [103, 47, 23], ⟨34, true, (1169/3125)⟩⟩, ⟨.polynomial 115, [78, 9, 103], ⟨357, false, (291251/1000000)⟩⟩]
def state65 : List Endpoint := [⟨357, false, (291251/1000000)⟩, ⟨34, true, (1169/3125)⟩, ⟨24, true, (329149/1000000)⟩, ⟨289, true, (177647/250000)⟩, ⟨249, true, (177647/250000)⟩, ⟨35, true, (724199/1000000)⟩, ⟨678, true, (12913/62500)⟩, ⟨367, true, (124349/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 71, [105, 29, 92], ⟨13, true, (376791/1000000)⟩⟩, ⟨.polynomial 72, [106, 103, 32], ⟨38, true, (63227/200000)⟩⟩, ⟨.polynomial 73, [107, 30, 49], ⟨39, true, (483177/1000000)⟩⟩, ⟨.polynomial 75, [107, 12, 89], ⟨56, true, (190821/500000)⟩⟩, ⟨.polynomial 104, [108, 12, 57], ⟨58, true, (107083/200000)⟩⟩, ⟨.polynomial 105, [13, 48, 89], ⟨89, true, (541701/1000000)⟩⟩, ⟨.polynomial 106, [107, 102, 13], ⟨237, true, (310349/1000000)⟩⟩, ⟨.polynomial 76, [108, 23, 54], ⟨239, true, (194061/500000)⟩⟩]
def state66 : List Endpoint := [⟨239, true, (194061/500000)⟩, ⟨237, true, (310349/1000000)⟩, ⟨89, true, (541701/1000000)⟩, ⟨58, true, (107083/200000)⟩, ⟨56, true, (190821/500000)⟩, ⟨39, true, (483177/1000000)⟩, ⟨38, true, (63227/200000)⟩, ⟨13, true, (376791/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 3, [107, 106, 20], ⟨245, true, (453047/1000000)⟩⟩, ⟨.polynomial 4, [108, 105, 39], ⟨247, true, (187199/500000)⟩⟩, ⟨.polynomial 77, [106, 24, 16], ⟨278, true, (198443/500000)⟩⟩, ⟨.polynomial 7, [24, 102, 95], ⟨389, true, (418253/1000000)⟩⟩, ⟨.polynomial 79, [100, 62, 33], ⟨149, true, (314531/1000000)⟩⟩, ⟨.polynomial 81, [61, 34, 97], ⟨189, true, (68077/200000)⟩⟩, ⟨.polynomial 116, [13, 10, 119, 71, 93], ⟨16, true, (24257/125000)⟩⟩, ⟨.polynomial 82, [20, 118, 14, 61, 92], ⟨15, true, (4353/25000)⟩⟩]
def state67 : List Endpoint := [⟨15, true, (4353/25000)⟩, ⟨16, true, (24257/125000)⟩, ⟨189, true, (68077/200000)⟩, ⟨149, true, (314531/1000000)⟩, ⟨389, true, (418253/1000000)⟩, ⟨278, true, (198443/500000)⟩, ⟨247, true, (187199/500000)⟩, ⟨245, true, (453047/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 117, [121, 62, 13, 12, 95], ⟨69, true, (24367/100000)⟩⟩, ⟨.polynomial 107, [19, 115, 59, 116, 88], ⟨26, true, (50403/500000)⟩⟩, ⟨.polynomial 83, [117, 29, 22, 114, 76], ⟨269, true, (28913/200000)⟩⟩, ⟨.polynomial 84, [118, 22, 71, 0, 89], ⟨268, true, (24331/250000)⟩⟩, ⟨.polynomial 12, [25, 113, 18, 76, 100], ⟨358, true, (178861/1000000)⟩⟩, ⟨.polynomial 13, [22, 113, 126, 116, 99], ⟨346, true, (36417/250000)⟩⟩, ⟨.polynomial 14, [27, 114, 127, 61, 100], ⟨356, true, (103697/500000)⟩⟩, ⟨.polynomial 18, [118, 113, 116, 59, 87], ⟨148, true, (159149/1000000)⟩⟩]
def state68 : List Endpoint := [⟨148, true, (159149/1000000)⟩, ⟨356, true, (103697/500000)⟩, ⟨346, true, (36417/250000)⟩, ⟨358, true, (178861/1000000)⟩, ⟨268, true, (24331/250000)⟩, ⟨269, true, (28913/200000)⟩, ⟨26, true, (50403/500000)⟩, ⟨69, true, (24367/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 120, [29, 114, 64, 3, 98], ⟨345, true, (181281/1000000)⟩⟩, ⟨.polynomial 21, [24, 12, 128, 120, 62], ⟨14, true, (314057/1000000)⟩⟩, ⟨.polynomial 108, [36, 123, 130, 19, 26], ⟨27, true, (239069/1000000)⟩⟩, ⟨.polynomial 108, [37, 124, 131, 20, 109], ⟨357, true, (183949/1000000)⟩⟩, ⟨.polynomial 87, [82, 125, 132, 18, 110], ⟨457, true, (36359/250000)⟩⟩, ⟨.polynomial 109, [2, 117, 63, 19, 97], ⟨47, true, (224637/1000000)⟩⟩, ⟨.polynomial 88, [134, 19, 38, 127, 112], ⟨578, true, (2597/15625)⟩⟩, ⟨.polynomial 24, [29, 121, 26, 124, 94], ⟨48, true, (88231/500000)⟩⟩]
def state69 : List Endpoint := [⟨48, true, (88231/500000)⟩, ⟨578, true, (2597/15625)⟩, ⟨47, true, (224637/1000000)⟩, ⟨457, true, (36359/250000)⟩, ⟨357, true, (183949/1000000)⟩, ⟨27, true, (239069/1000000)⟩, ⟨14, true, (314057/1000000)⟩, ⟨345, true, (181281/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨48, true, (88231/500000)⟩, ⟨578, true, (2597/15625)⟩, ⟨47, true, (224637/1000000)⟩, ⟨457, true, (36359/250000)⟩, ⟨357, true, (183949/1000000)⟩, ⟨27, true, (239069/1000000)⟩, ⟨14, true, (314057/1000000)⟩, ⟨345, true, (181281/1000000)⟩, ⟨148, true, (159149/1000000)⟩, ⟨356, true, (103697/500000)⟩, ⟨346, true, (36417/250000)⟩, ⟨268, true, (24331/250000)⟩, ⟨269, true, (28913/200000)⟩, ⟨26, true, (50403/500000)⟩, ⟨69, true, (24367/100000)⟩, ⟨15, true, (4353/25000)⟩, ⟨16, true, (24257/125000)⟩, ⟨189, true, (68077/200000)⟩, ⟨149, true, (314531/1000000)⟩, ⟨389, true, (418253/1000000)⟩, ⟨247, true, (187199/500000)⟩, ⟨245, true, (453047/1000000)⟩, ⟨239, true, (194061/500000)⟩, ⟨89, true, (541701/1000000)⟩, ⟨56, true, (190821/500000)⟩, ⟨39, true, (483177/1000000)⟩, ⟨38, true, (63227/200000)⟩, ⟨13, true, (376791/1000000)⟩, ⟨289, true, (177647/250000)⟩, ⟨249, true, (177647/250000)⟩, ⟨35, true, (724199/1000000)⟩, ⟨78, true, (279607/1000000)⟩, ⟨67, true, (97821/500000)⟩, ⟨37, true, (438353/1000000)⟩, ⟨456, true, (267047/1000000)⟩, ⟨378, true, (232253/1000000)⟩, ⟨167, false, (147749/500000)⟩, ⟨689, true, (21033/50000)⟩, ⟨478, true, (55877/500000)⟩, ⟨367, false, (104693/500000)⟩, ⟨179, true, (2457/20000)⟩, ⟨468, true, (58669/500000)⟩, ⟨47, false, (208343/500000)⟩, ⟨369, false, (284097/1000000)⟩, ⟨368, true, (26027/200000)⟩, ⟨135, false, (25677/31250)⟩, ⟨589, true, (72133/500000)⟩, ⟨17, true, (87043/500000)⟩, ⟨29, true, (154789/1000000)⟩, ⟨137, false, (416403/1000000)⟩, ⟨37, false, (54713/100000)⟩, ⟨25, true, (418773/1000000)⟩, ⟨489, true, (14503/125000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨24, false, (558750440127/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 29, 30, 31, 35, 36, 37, 40, 41, 42, 44, 45, 47, 50, 51, 52, 53, 55, 58, 59, 63, 64, 65, 66, 67, 70, 73, 74, 83, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 25, [92, 52, 28, 85, 57], ⟨248, true, (123499/1000000)⟩⟩, ⟨.polynomial 110, [86, 47, 20, 83, 59], ⟨489, true, (14571/125000)⟩⟩, ⟨.polynomial 26, [50, 20, 97, 31, 70], ⟨129, true, (70193/500000)⟩⟩, ⟨.polynomial 27, [25, 79, 31, 86, 60], ⟨279, true, (20519/125000)⟩⟩, ⟨.polynomial 89, [33, 80, 0, 2, 63], ⟨479, true, (2471/25000)⟩⟩, ⟨.polynomial 29, [92, 101, 85, 35, 91, 20, 74], ⟨137, true, (14589/62500)⟩⟩, ⟨.polynomial 118, [47, 57, 100, 27, 6, 96, 69], ⟨46, true, (137531/1000000)⟩⟩, ⟨.polynomial 111, [34, 95, 1, 20, 54, 100, 57], ⟨126, true, (34161/250000)⟩⟩]
def state70 : List Endpoint := [⟨126, true, (34161/250000)⟩, ⟨46, true, (137531/1000000)⟩, ⟨137, true, (14589/62500)⟩, ⟨479, true, (2471/25000)⟩, ⟨279, true, (20519/125000)⟩, ⟨129, true, (70193/500000)⟩, ⟨489, true, (14571/125000)⟩, ⟨248, true, (123499/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 33, [88, 36, 46, 5, 16, 4, 72], ⟨178, true, (125143/1000000)⟩⟩, ⟨.polynomial 90, [26, 106, 32, 93, 104, 53, 52], ⟨18, true, (331353/1000000)⟩⟩, ⟨.polynomial 91, [27, 103, 38, 94, 7, 54, 71], ⟨369, true, (15101/100000)⟩⟩, ⟨.polynomial 112, [26, 94, 90, 44, 106, 15, 60], ⟨59, true, (177873/1000000)⟩⟩, ⟨.polynomial 121, [2, 95, 29, 45, 107, 47, 79], ⟨137, true, (236729/1000000)⟩⟩, ⟨.polynomial 92, [40, 8, 108, 99, 38, 93, 55], ⟨139, true, (10331/40000)⟩⟩, ⟨.polynomial 113, [41, 91, 0, 110, 109, 18, 84], ⟨157, true, (100207/1000000)⟩⟩, ⟨.polynomial 93, [42, 52, 1, 109, 110, 59, 85], ⟨168, true, (128023/500000)⟩⟩]
def state71 : List Endpoint := [⟨168, true, (128023/500000)⟩, ⟨157, true, (100207/1000000)⟩, ⟨139, true, (10331/40000)⟩, ⟨137, true, (236729/1000000)⟩, ⟨59, true, (177873/1000000)⟩, ⟨369, true, (15101/100000)⟩, ⟨18, true, (331353/1000000)⟩, ⟨178, true, (125143/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 44, [46, 56, 31, 99, 43, 93, 61], ⟨79, true, (21329/125000)⟩⟩, ⟨.polynomial 94, [30, 10, 108], ⟨24, true, (331337/1000000)⟩⟩, ⟨.polynomial 45, [23, 114, 107], ⟨25, true, (425069/1000000)⟩⟩, ⟨.polynomial 95, [116, 12, 29], ⟨34, true, (376199/1000000)⟩⟩, ⟨.polynomial 114, [92, 117, 44], ⟨356, false, (173981/500000)⟩⟩, ⟨.polynomial 46, [93, 117, 25], ⟨37, false, (109131/200000)⟩⟩, ⟨.polynomial 47, [119, 38, 106], ⟨13, true, (47507/125000)⟩⟩, ⟨.polynomial 48, [120, 37, 12], ⟨39, true, (1524/3125)⟩⟩]
def state72 : List Endpoint := [⟨39, true, (1524/3125)⟩, ⟨13, true, (47507/125000)⟩, ⟨37, false, (109131/200000)⟩, ⟨356, false, (173981/500000)⟩, ⟨34, true, (376199/1000000)⟩, ⟨25, true, (425069/1000000)⟩, ⟨24, true, (331337/1000000)⟩, ⟨79, true, (21329/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 119, [120, 55, 25], ⟨58, true, (107763/200000)⟩⟩, ⟨.polynomial 53, [118, 37, 14], ⟨239, true, (15543/40000)⟩⟩, ⟨.polynomial 97, [112, 109, 21], ⟨349, true, (116353/250000)⟩⟩, ⟨.polynomial 122, [31, 14, 12], ⟨135, true, (104177/200000)⟩⟩, ⟨.polynomial 58, [32, 111, 105], ⟨359, true, (369949/1000000)⟩⟩, ⟨.polynomial 98, [113, 68, 65], ⟨137, false, (102971/250000)⟩⟩, ⟨.polynomial 99, [0, 113, 84], ⟨139, false, (259779/500000)⟩⟩, ⟨.polynomial 60, [34, 111, 16], ⟨145, true, (338643/1000000)⟩⟩]
def state73 : List Endpoint := [⟨145, true, (338643/1000000)⟩, ⟨139, false, (259779/500000)⟩, ⟨137, false, (102971/250000)⟩, ⟨359, true, (369949/1000000)⟩, ⟨135, true, (104177/200000)⟩, ⟨349, true, (116353/250000)⟩, ⟨239, true, (15543/40000)⟩, ⟨58, true, (107763/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 100, [112, 27, 72], ⟨149, true, (31469/100000)⟩⟩, ⟨.polynomial 61, [24, 73, 109], ⟨189, true, (340993/1000000)⟩⟩, ⟨.polynomial 64, [39, 94], ⟨29, true, (2484/15625)⟩⟩, ⟨.polynomial 65, [12, 13], ⟨17, true, (177339/1000000)⟩⟩, ⟨.polynomial 101, [7, 93], ⟨589, true, (144843/1000000)⟩⟩, ⟨.polynomial 123, [44], ⟨135, false, (818719/1000000)⟩⟩, ⟨.polynomial 123, [10], ⟨345, false, (95823/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [114, 130, 32, 52, 65, 131, 124], ⟨368, true, (130139/1000000)⟩⟩]
def state74 : List Endpoint := [⟨368, true, (130139/1000000)⟩, ⟨345, false, (95823/200000)⟩, ⟨135, false, (818719/1000000)⟩, ⟨589, true, (144843/1000000)⟩, ⟨17, true, (177339/1000000)⟩, ⟨29, true, (2484/15625)⟩, ⟨189, true, (340993/1000000)⟩, ⟨149, true, (31469/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨368, true, (130139/1000000)⟩, ⟨345, false, (95823/200000)⟩, ⟨135, false, (818719/1000000)⟩, ⟨589, true, (144843/1000000)⟩, ⟨17, true, (177339/1000000)⟩, ⟨29, true, (2484/15625)⟩, ⟨189, true, (340993/1000000)⟩, ⟨149, true, (31469/100000)⟩, ⟨145, true, (338643/1000000)⟩, ⟨139, false, (259779/500000)⟩, ⟨137, false, (102971/250000)⟩, ⟨359, true, (369949/1000000)⟩, ⟨135, true, (104177/200000)⟩, ⟨349, true, (116353/250000)⟩, ⟨239, true, (15543/40000)⟩, ⟨58, true, (107763/200000)⟩, ⟨39, true, (1524/3125)⟩, ⟨13, true, (47507/125000)⟩, ⟨37, false, (109131/200000)⟩, ⟨356, false, (173981/500000)⟩, ⟨34, true, (376199/1000000)⟩, ⟨25, true, (425069/1000000)⟩, ⟨24, true, (331337/1000000)⟩, ⟨79, true, (21329/125000)⟩, ⟨168, true, (128023/500000)⟩, ⟨157, true, (100207/1000000)⟩, ⟨137, true, (236729/1000000)⟩, ⟨59, true, (177873/1000000)⟩, ⟨369, true, (15101/100000)⟩, ⟨18, true, (331353/1000000)⟩, ⟨178, true, (125143/1000000)⟩, ⟨126, true, (34161/250000)⟩, ⟨46, true, (137531/1000000)⟩, ⟨479, true, (2471/25000)⟩, ⟨279, true, (20519/125000)⟩, ⟨489, true, (14571/125000)⟩, ⟨248, true, (123499/1000000)⟩, ⟨48, true, (88231/500000)⟩, ⟨578, true, (2597/15625)⟩, ⟨47, true, (224637/1000000)⟩, ⟨457, true, (36359/250000)⟩, ⟨357, true, (183949/1000000)⟩, ⟨14, true, (314057/1000000)⟩, ⟨148, true, (159149/1000000)⟩, ⟨356, true, (103697/500000)⟩, ⟨268, true, (24331/250000)⟩, ⟨26, true, (50403/500000)⟩, ⟨15, true, (4353/25000)⟩, ⟨389, true, (418253/1000000)⟩, ⟨247, true, (187199/500000)⟩, ⟨245, true, (453047/1000000)⟩, ⟨56, true, (190821/500000)⟩, ⟨289, true, (177647/250000)⟩, ⟨249, true, (177647/250000)⟩, ⟨35, true, (724199/1000000)⟩, ⟨67, true, (97821/500000)⟩, ⟨37, true, (438353/1000000)⟩, ⟨456, true, (267047/1000000)⟩, ⟨478, true, (55877/500000)⟩, ⟨179, true, (2457/20000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 51, 53, 55, 59, 60, 61, 64, 68, 69, 70, 72, 73, 74, 78, 80, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 45, 100, 46, 39, 49, 58], ⟨467, true, (191177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [80, 45, 52, 104, 18, 48], ⟨16, true, (196009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [81, 46, 53, 105, 18, 29], ⟨69, true, (49273/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [82, 47, 54, 106, 80, 14], ⟨369, false, (139851/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, true⟩, [83, 45, 106, 60, 24, 80], ⟨47, false, (103791/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,1, false⟩, [84, 46, 107, 61, 47, 98, 68], ⟨147, false, (208429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [84, 96, 4, 109, 85, 53], ⟨56, false, (20713/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [85, 97, 5, 110, 27, 100], ⟨346, true, (146023/1000000)⟩⟩]
def state75 : List Endpoint := [⟨346, true, (146023/1000000)⟩, ⟨56, false, (20713/40000)⟩, ⟨147, false, (208429/1000000)⟩, ⟨47, false, (103791/250000)⟩, ⟨369, false, (139851/500000)⟩, ⟨69, true, (49273/200000)⟩, ⟨16, true, (196009/1000000)⟩, ⟨467, true, (191177/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [86, 98, 6, 111, 62, 20], ⟨356, true, (10429/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 99, 7, 112, 46, 100, 52], ⟨468, true, (118063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 100, 8, 113, 33, 99, 69], ⟨679, true, (22201/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [87, 51, 113, 50, 112, 18, 96], ⟨179, true, (122879/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [5, 96, 67, 114, 115, 31], ⟨367, false, (103137/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [6, 97, 68, 115, 50, 101, 3], ⟨478, true, (11249/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 104, 45, 113, 67, 27, 21], ⟨469, true, (418219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 105, 46, 114, 67, 63, 21], ⟨689, true, (42201/100000)⟩⟩]
def state76 : List Endpoint := [⟨689, true, (42201/100000)⟩, ⟨469, true, (418219/1000000)⟩, ⟨478, true, (11249/100000)⟩, ⟨367, false, (103137/500000)⟩, ⟨179, true, (122879/1000000)⟩, ⟨679, true, (22201/200000)⟩, ⟨468, true, (118063/1000000)⟩, ⟨356, true, (10429/50000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [88, 73, 112, 113, 38, 37], ⟨26, true, (2039/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [77, 16, 111, 114, 70, 51], ⟨269, true, (72287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [78, 17, 112, 115, 87, 12], ⟨167, false, (9217/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [90, 4, 1, 116, 55, 71], ⟨268, true, (19471/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [91, 53, 54, 69, 118, 111, 68], ⟨378, true, (234237/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [87, 5, 3, 1, 71, 109, 108], ⟨456, true, (67307/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [86, 104, 111, 1, 36, 74], ⟨279, true, (164219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [86, 48, 109, 63, 43, 77, 40], ⟨37, true, (27591/62500)⟩⟩]
def state77 : List Endpoint := [⟨37, true, (27591/62500)⟩, ⟨279, true, (164219/1000000)⟩, ⟨456, true, (67307/250000)⟩, ⟨378, true, (234237/1000000)⟩, ⟨268, true, (19471/200000)⟩, ⟨167, false, (9217/31250)⟩, ⟨269, true, (72287/500000)⟩, ⟨26, true, (2039/20000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨37, true, (27591/62500)⟩, ⟨279, true, (164219/1000000)⟩, ⟨456, true, (67307/250000)⟩, ⟨378, true, (234237/1000000)⟩, ⟨268, true, (19471/200000)⟩, ⟨167, false, (9217/31250)⟩, ⟨269, true, (72287/500000)⟩, ⟨26, true, (2039/20000)⟩, ⟨689, true, (42201/100000)⟩, ⟨478, true, (11249/100000)⟩, ⟨367, false, (103137/500000)⟩, ⟨179, true, (122879/1000000)⟩, ⟨679, true, (22201/200000)⟩, ⟨468, true, (118063/1000000)⟩, ⟨356, true, (10429/50000)⟩, ⟨346, true, (146023/1000000)⟩, ⟨47, false, (103791/250000)⟩, ⟨369, false, (139851/500000)⟩, ⟨69, true, (49273/200000)⟩, ⟨16, true, (196009/1000000)⟩, ⟨467, true, (191177/1000000)⟩, ⟨368, true, (130139/1000000)⟩, ⟨345, false, (95823/200000)⟩, ⟨135, false, (818719/1000000)⟩, ⟨589, true, (144843/1000000)⟩, ⟨17, true, (177339/1000000)⟩, ⟨29, true, (2484/15625)⟩, ⟨145, true, (338643/1000000)⟩, ⟨139, false, (259779/500000)⟩, ⟨137, false, (102971/250000)⟩, ⟨135, true, (104177/200000)⟩, ⟨58, true, (107763/200000)⟩, ⟨37, false, (109131/200000)⟩, ⟨25, true, (425069/1000000)⟩, ⟨79, true, (21329/125000)⟩, ⟨168, true, (128023/500000)⟩, ⟨157, true, (100207/1000000)⟩, ⟨137, true, (236729/1000000)⟩, ⟨59, true, (177873/1000000)⟩, ⟨369, true, (15101/100000)⟩, ⟨18, true, (331353/1000000)⟩, ⟨178, true, (125143/1000000)⟩, ⟨46, true, (137531/1000000)⟩, ⟨479, true, (2471/25000)⟩, ⟨489, true, (14571/125000)⟩, ⟨248, true, (123499/1000000)⟩, ⟨48, true, (88231/500000)⟩, ⟨578, true, (2597/15625)⟩, ⟨47, true, (224637/1000000)⟩, ⟨457, true, (36359/250000)⟩, ⟨15, true, (4353/25000)⟩, ⟨56, true, (190821/500000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 39, 42, 45, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64, 71, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 36, 78, 49, 42, 51, 19], ⟨67, true, (24923/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [56, 37, 79, 50, 47, 32, 41], ⟨78, true, (143951/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [57, 38, 80, 51, 17, 16, 84], ⟨367, true, (24967/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 14, 46, 81, 16, 38, 11], ⟨678, true, (208481/1000000)⟩⟩, ⟨.polynomial 0, [1, 80], ⟨35, true, (144937/200000)⟩⟩, ⟨.polynomial 68, [91, 17], ⟨249, true, (142171/200000)⟩⟩, ⟨.polynomial 69, [92, 18], ⟨289, true, (142171/200000)⟩⟩, ⟨.polynomial 102, [14, 49, 96], ⟨24, true, (332481/1000000)⟩⟩]
def state78 : List Endpoint := [⟨24, true, (332481/1000000)⟩, ⟨289, true, (142171/200000)⟩, ⟨249, true, (142171/200000)⟩, ⟨35, true, (144937/200000)⟩, ⟨678, true, (208481/1000000)⟩, ⟨367, true, (24967/200000)⟩, ⟨78, true, (143951/500000)⟩, ⟨67, true, (24923/125000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 103, [103, 50, 23], ⟨34, true, (188277/500000)⟩⟩, ⟨.polynomial 115, [80, 9, 103], ⟨357, false, (72037/250000)⟩⟩, ⟨.polynomial 71, [105, 29, 92], ⟨13, true, (382009/1000000)⟩⟩, ⟨.polynomial 72, [106, 103, 32], ⟨38, true, (316139/1000000)⟩⟩, ⟨.polynomial 73, [107, 30, 51], ⟨39, true, (3923/8000)⟩⟩, ⟨.polynomial 75, [107, 12, 89], ⟨56, true, (48173/125000)⟩⟩, ⟨.polynomial 104, [108, 12, 61], ⟨58, true, (54711/100000)⟩⟩, ⟨.polynomial 105, [13, 49, 89], ⟨89, true, (275767/500000)⟩⟩]
def state79 : List Endpoint := [⟨89, true, (275767/500000)⟩, ⟨58, true, (54711/100000)⟩, ⟨56, true, (48173/125000)⟩, ⟨39, true, (3923/8000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨13, true, (382009/1000000)⟩, ⟨357, false, (72037/250000)⟩, ⟨34, true, (188277/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 106, [107, 102, 13], ⟨237, true, (62167/200000)⟩⟩, ⟨.polynomial 76, [108, 23, 56], ⟨239, true, (48573/125000)⟩⟩, ⟨.polynomial 3, [107, 106, 20], ⟨245, true, (113807/250000)⟩⟩, ⟨.polynomial 4, [108, 105, 39], ⟨247, true, (377177/1000000)⟩⟩, ⟨.polynomial 77, [106, 24, 16], ⟨278, true, (99709/250000)⟩⟩, ⟨.polynomial 7, [24, 102, 95], ⟨389, true, (420237/1000000)⟩⟩, ⟨.polynomial 79, [100, 65, 33], ⟨149, true, (314719/1000000)⟩⟩, ⟨.polynomial 81, [64, 34, 97], ⟨189, true, (170511/500000)⟩⟩]
def state80 : List Endpoint := [⟨189, true, (170511/500000)⟩, ⟨149, true, (314719/1000000)⟩, ⟨389, true, (420237/1000000)⟩, ⟨278, true, (99709/250000)⟩, ⟨247, true, (377177/1000000)⟩, ⟨245, true, (113807/250000)⟩, ⟨239, true, (48573/125000)⟩, ⟨237, true, (62167/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 116, [13, 10, 119, 74, 95], ⟨16, true, (198653/1000000)⟩⟩, ⟨.polynomial 82, [20, 118, 14, 63, 94], ⟨15, true, (178059/1000000)⟩⟩, ⟨.polynomial 117, [121, 64, 13, 12, 97], ⟨69, true, (124923/500000)⟩⟩, ⟨.polynomial 107, [19, 115, 60, 116, 91], ⟨26, true, (12763/125000)⟩⟩, ⟨.polynomial 83, [117, 29, 22, 114, 80], ⟨269, true, (144629/1000000)⟩⟩, ⟨.polynomial 84, [118, 22, 74, 0, 92], ⟨268, true, (6087/62500)⟩⟩, ⟨.polynomial 13, [21, 112, 125, 115, 100], ⟨346, true, (146083/1000000)⟩⟩, ⟨.polynomial 14, [26, 113, 126, 61, 101], ⟨356, true, (104331/500000)⟩⟩]
def state81 : List Endpoint := [⟨356, true, (104331/500000)⟩, ⟨346, true, (146083/1000000)⟩, ⟨268, true, (6087/62500)⟩, ⟨269, true, (144629/1000000)⟩, ⟨26, true, (12763/125000)⟩, ⟨69, true, (124923/500000)⟩, ⟨15, true, (178059/1000000)⟩, ⟨16, true, (198653/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 18, [117, 112, 115, 59, 54], ⟨148, true, (80953/500000)⟩⟩, ⟨.polynomial 21, [22, 10, 126, 118, 61], ⟨14, true, (160043/500000)⟩⟩, ⟨.polynomial 108, [34, 121, 128, 17, 24], ⟨27, true, (121401/500000)⟩⟩, ⟨.polynomial 108, [35, 122, 129, 18, 108], ⟨357, true, (184831/1000000)⟩⟩, ⟨.polynomial 87, [84, 123, 130, 16, 109], ⟨457, true, (7393/50000)⟩⟩, ⟨.polynomial 109, [2, 115, 62, 17, 98], ⟨47, true, (9197/40000)⟩⟩, ⟨.polynomial 88, [132, 17, 36, 125, 111], ⟨578, true, (6749/40000)⟩⟩, ⟨.polynomial 24, [27, 119, 24, 122, 96], ⟨48, true, (89443/500000)⟩⟩]
def state82 : List Endpoint := [⟨48, true, (89443/500000)⟩, ⟨578, true, (6749/40000)⟩, ⟨47, true, (9197/40000)⟩, ⟨457, true, (7393/50000)⟩, ⟨357, true, (184831/1000000)⟩, ⟨27, true, (121401/500000)⟩, ⟨14, true, (160043/500000)⟩, ⟨148, true, (80953/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨48, true, (89443/500000)⟩, ⟨578, true, (6749/40000)⟩, ⟨47, true, (9197/40000)⟩, ⟨457, true, (7393/50000)⟩, ⟨357, true, (184831/1000000)⟩, ⟨27, true, (121401/500000)⟩, ⟨14, true, (160043/500000)⟩, ⟨148, true, (80953/500000)⟩, ⟨356, true, (104331/500000)⟩, ⟨346, true, (146083/1000000)⟩, ⟨268, true, (6087/62500)⟩, ⟨269, true, (144629/1000000)⟩, ⟨26, true, (12763/125000)⟩, ⟨69, true, (124923/500000)⟩, ⟨15, true, (178059/1000000)⟩, ⟨16, true, (198653/1000000)⟩, ⟨189, true, (170511/500000)⟩, ⟨149, true, (314719/1000000)⟩, ⟨389, true, (420237/1000000)⟩, ⟨247, true, (377177/1000000)⟩, ⟨245, true, (113807/250000)⟩, ⟨239, true, (48573/125000)⟩, ⟨89, true, (275767/500000)⟩, ⟨56, true, (48173/125000)⟩, ⟨39, true, (3923/8000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨13, true, (382009/1000000)⟩, ⟨289, true, (142171/200000)⟩, ⟨249, true, (142171/200000)⟩, ⟨35, true, (144937/200000)⟩, ⟨78, true, (143951/500000)⟩, ⟨67, true, (24923/125000)⟩, ⟨37, true, (27591/62500)⟩, ⟨456, true, (67307/250000)⟩, ⟨378, true, (234237/1000000)⟩, ⟨167, false, (9217/31250)⟩, ⟨689, true, (42201/100000)⟩, ⟨478, true, (11249/100000)⟩, ⟨367, false, (103137/500000)⟩, ⟨179, true, (122879/1000000)⟩, ⟨468, true, (118063/1000000)⟩, ⟨47, false, (103791/250000)⟩, ⟨369, false, (139851/500000)⟩, ⟨368, true, (130139/1000000)⟩, ⟨135, false, (818719/1000000)⟩, ⟨589, true, (144843/1000000)⟩, ⟨17, true, (177339/1000000)⟩, ⟨29, true, (2484/15625)⟩, ⟨137, false, (102971/250000)⟩, ⟨37, false, (109131/200000)⟩, ⟨25, true, (425069/1000000)⟩, ⟨137, true, (236729/1000000)⟩, ⟨489, true, (14571/125000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨179, false, (100336880747/500000000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 28, 29, 33, 34, 35, 38, 39, 40, 42, 43, 45, 48, 49, 50, 51, 53, 56, 57, 61, 63, 64, 65, 66, 69, 72, 73, 77, 84, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 25, [91, 52, 27, 84, 57], ⟨248, true, (6181/50000)⟩⟩, ⟨.polynomial 110, [85, 46, 19, 82, 59], ⟨489, true, (58549/500000)⟩⟩, ⟨.polynomial 26, [49, 19, 96, 30, 70], ⟨129, true, (8879/62500)⟩⟩, ⟨.polynomial 27, [24, 78, 30, 85, 60], ⟨279, true, (164261/1000000)⟩⟩, ⟨.polynomial 89, [32, 79, 0, 2, 63], ⟨479, true, (12373/125000)⟩⟩, ⟨.polynomial 118, [45, 55, 98, 25, 5, 94, 68], ⟨46, true, (27883/200000)⟩⟩, ⟨.polynomial 111, [32, 93, 57, 18, 52, 98, 55], ⟨126, true, (13963/100000)⟩⟩, ⟨.polynomial 33, [86, 34, 44, 4, 14, 3, 71], ⟨178, true, (15757/125000)⟩⟩]
def state83 : List Endpoint := [⟨178, true, (15757/125000)⟩, ⟨126, true, (13963/100000)⟩, ⟨46, true, (27883/200000)⟩, ⟨479, true, (12373/125000)⟩, ⟨279, true, (164261/1000000)⟩, ⟨129, true, (8879/62500)⟩, ⟨489, true, (58549/500000)⟩, ⟨248, true, (6181/50000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 90, [24, 104, 30, 91, 102, 51, 50], ⟨18, true, (170021/500000)⟩⟩, ⟨.polynomial 91, [25, 101, 36, 92, 6, 52, 70], ⟨369, true, (37851/250000)⟩⟩, ⟨.polynomial 112, [24, 92, 88, 42, 104, 14, 58], ⟨59, true, (90807/500000)⟩⟩, ⟨.polynomial 121, [2, 93, 27, 43, 105, 45, 78], ⟨137, true, (29933/125000)⟩⟩, ⟨.polynomial 92, [38, 7, 106, 97, 36, 91, 53], ⟨139, true, (262209/1000000)⟩⟩, ⟨.polynomial 113, [39, 89, 0, 108, 107, 17, 83], ⟨157, true, (50717/500000)⟩⟩, ⟨.polynomial 93, [40, 50, 1, 107, 108, 57, 84], ⟨168, true, (130047/500000)⟩⟩, ⟨.polynomial 44, [44, 54, 29, 97, 41, 91, 59], ⟨79, true, (34477/200000)⟩⟩]
def state84 : List Endpoint := [⟨79, true, (34477/200000)⟩, ⟨168, true, (130047/500000)⟩, ⟨157, true, (50717/500000)⟩, ⟨139, true, (262209/1000000)⟩, ⟨137, true, (29933/125000)⟩, ⟨59, true, (90807/500000)⟩, ⟨369, true, (37851/250000)⟩, ⟨18, true, (170021/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 94, [28, 10, 106], ⟨24, true, (334519/1000000)⟩⟩, ⟨.polynomial 45, [22, 112, 105], ⟨25, true, (214401/500000)⟩⟩, ⟨.polynomial 95, [114, 12, 27], ⟨34, true, (189249/500000)⟩⟩, ⟨.polynomial 114, [91, 115, 42], ⟨356, false, (17211/50000)⟩⟩, ⟨.polynomial 46, [92, 115, 24], ⟨37, false, (544773/1000000)⟩⟩, ⟨.polynomial 47, [117, 36, 104], ⟨13, true, (384653/1000000)⟩⟩, ⟨.polynomial 48, [118, 35, 12], ⟨39, true, (1977/4000)⟩⟩, ⟨.polynomial 119, [118, 53, 24], ⟨58, true, (549627/1000000)⟩⟩]
def state85 : List Endpoint := [⟨58, true, (549627/1000000)⟩, ⟨39, true, (1977/4000)⟩, ⟨13, true, (384653/1000000)⟩, ⟨37, false, (544773/1000000)⟩, ⟨356, false, (17211/50000)⟩, ⟨34, true, (189249/500000)⟩, ⟨25, true, (214401/500000)⟩, ⟨24, true, (334519/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 53, [116, 35, 14], ⟨239, true, (389033/1000000)⟩⟩, ⟨.polynomial 97, [110, 107, 20], ⟨349, true, (116389/250000)⟩⟩, ⟨.polynomial 122, [30, 14, 12], ⟨135, true, (525729/1000000)⟩⟩, ⟨.polynomial 58, [31, 109, 103], ⟨359, true, (370831/1000000)⟩⟩, ⟨.polynomial 98, [111, 66, 63], ⟨137, false, (204109/500000)⟩⟩, ⟨.polynomial 99, [0, 111, 83], ⟨139, false, (128973/250000)⟩⟩, ⟨.polynomial 60, [33, 109, 16], ⟨145, true, (171147/500000)⟩⟩, ⟨.polynomial 100, [110, 26, 70], ⟨149, true, (314863/1000000)⟩⟩]
def state86 : List Endpoint := [⟨149, true, (314863/1000000)⟩, ⟨145, true, (171147/500000)⟩, ⟨139, false, (128973/250000)⟩, ⟨137, false, (204109/500000)⟩, ⟨359, true, (370831/1000000)⟩, ⟨135, true, (525729/1000000)⟩, ⟨349, true, (116389/250000)⟩, ⟨239, true, (389033/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 61, [24, 71, 107], ⟨189, true, (68387/200000)⟩⟩, ⟨.polynomial 64, [38, 93], ⟨29, true, (80729/500000)⟩⟩, ⟨.polynomial 65, [12, 13], ⟨17, true, (35963/200000)⟩⟩, ⟨.polynomial 101, [7, 92], ⟨589, true, (145189/1000000)⟩⟩, ⟨.polynomial 124, [5], ⟨134, false, (328853/500000)⟩⟩, ⟨.polynomial 123, [10], ⟨345, false, (474271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [111, 48, 131, 50, 40, 57, 75], ⟨467, true, (193351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [111, 47, 62, 135, 17, 53], ⟨16, true, (200337/1000000)⟩⟩]
def state87 : List Endpoint := [⟨16, true, (200337/1000000)⟩, ⟨467, true, (193351/1000000)⟩, ⟨345, false, (474271/1000000)⟩, ⟨134, false, (328853/500000)⟩, ⟨589, true, (145189/1000000)⟩, ⟨17, true, (35963/200000)⟩, ⟨29, true, (80729/500000)⟩, ⟨189, true, (68387/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨16, true, (200337/1000000)⟩, ⟨467, true, (193351/1000000)⟩, ⟨345, false, (474271/1000000)⟩, ⟨134, false, (328853/500000)⟩, ⟨589, true, (145189/1000000)⟩, ⟨17, true, (35963/200000)⟩, ⟨29, true, (80729/500000)⟩, ⟨189, true, (68387/200000)⟩, ⟨149, true, (314863/1000000)⟩, ⟨145, true, (171147/500000)⟩, ⟨139, false, (128973/250000)⟩, ⟨137, false, (204109/500000)⟩, ⟨359, true, (370831/1000000)⟩, ⟨135, true, (525729/1000000)⟩, ⟨349, true, (116389/250000)⟩, ⟨239, true, (389033/1000000)⟩, ⟨58, true, (549627/1000000)⟩, ⟨39, true, (1977/4000)⟩, ⟨13, true, (384653/1000000)⟩, ⟨37, false, (544773/1000000)⟩, ⟨356, false, (17211/50000)⟩, ⟨34, true, (189249/500000)⟩, ⟨25, true, (214401/500000)⟩, ⟨24, true, (334519/1000000)⟩, ⟨79, true, (34477/200000)⟩, ⟨168, true, (130047/500000)⟩, ⟨157, true, (50717/500000)⟩, ⟨137, true, (29933/125000)⟩, ⟨59, true, (90807/500000)⟩, ⟨369, true, (37851/250000)⟩, ⟨18, true, (170021/500000)⟩, ⟨178, true, (15757/125000)⟩, ⟨126, true, (13963/100000)⟩, ⟨46, true, (27883/200000)⟩, ⟨479, true, (12373/125000)⟩, ⟨279, true, (164261/1000000)⟩, ⟨489, true, (58549/500000)⟩, ⟨248, true, (6181/50000)⟩, ⟨48, true, (89443/500000)⟩, ⟨578, true, (6749/40000)⟩, ⟨47, true, (9197/40000)⟩, ⟨457, true, (7393/50000)⟩, ⟨357, true, (184831/1000000)⟩, ⟨14, true, (160043/500000)⟩, ⟨148, true, (80953/500000)⟩, ⟨356, true, (104331/500000)⟩, ⟨15, true, (178059/1000000)⟩, ⟨389, true, (420237/1000000)⟩, ⟨247, true, (377177/1000000)⟩, ⟨245, true, (113807/250000)⟩, ⟨56, true, (48173/125000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨289, true, (142171/200000)⟩, ⟨249, true, (142171/200000)⟩, ⟨35, true, (144937/200000)⟩, ⟨67, true, (24923/125000)⟩, ⟨37, true, (27591/62500)⟩, ⟨456, true, (67307/250000)⟩, ⟨179, true, (122879/1000000)⟩, ⟨368, true, (130139/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 54, 58, 59, 60, 63, 65, 67, 68, 69, 71, 72, 73, 79, 83, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [78, 45, 50, 102, 17, 28], ⟨69, true, (50417/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [79, 46, 51, 103, 77, 13], ⟨369, false, (55229/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, true⟩, [80, 44, 103, 58, 23, 77], ⟨47, false, (82833/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,1, false⟩, [81, 45, 104, 59, 46, 95, 65], ⟨147, false, (206197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [81, 93, 4, 106, 82, 50], ⟨56, false, (103433/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [82, 94, 5, 107, 26, 97], ⟨346, true, (18301/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [83, 95, 6, 108, 60, 19], ⟨356, true, (209473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [84, 96, 7, 109, 45, 97, 51], ⟨468, true, (118931/1000000)⟩⟩]
def state88 : List Endpoint := [⟨468, true, (118931/1000000)⟩, ⟨356, true, (209473/1000000)⟩, ⟨346, true, (18301/125000)⟩, ⟨56, false, (103433/200000)⟩, ⟨147, false, (206197/1000000)⟩, ⟨47, false, (82833/200000)⟩, ⟨369, false, (55229/200000)⟩, ⟨69, true, (50417/200000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 97, 8, 110, 32, 96, 66], ⟨679, true, (13913/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 50, 110, 49, 109, 17, 93], ⟨179, true, (122903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [5, 93, 65, 111, 112, 30], ⟨367, false, (203697/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [6, 94, 66, 112, 49, 98, 3], ⟨478, true, (113107/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [84, 101, 44, 110, 65, 26, 20], ⟨469, true, (104803/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 102, 45, 111, 65, 60, 20], ⟨689, true, (423517/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [85, 71, 109, 110, 37, 36], ⟨26, true, (51441/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [75, 16, 108, 111, 68, 50], ⟨269, true, (36159/250000)⟩⟩]
def state89 : List Endpoint := [⟨269, true, (36159/250000)⟩, ⟨26, true, (51441/500000)⟩, ⟨689, true, (423517/1000000)⟩, ⟨469, true, (104803/250000)⟩, ⟨478, true, (113107/1000000)⟩, ⟨367, false, (203697/1000000)⟩, ⟨179, true, (122903/1000000)⟩, ⟨679, true, (13913/125000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [76, 17, 109, 112, 84, 12], ⟨167, false, (11783/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [87, 4, 1, 113, 54, 69], ⟨268, true, (97413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [88, 52, 53, 66, 115, 108, 65], ⟨378, true, (236153/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [84, 5, 3, 1, 68, 106, 105], ⟨456, true, (270929/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [83, 101, 108, 1, 35, 72], ⟨279, true, (20541/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [83, 47, 106, 62, 42, 75, 39], ⟨37, true, (444113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [84, 48, 107, 63, 55, 72, 22], ⟨67, true, (202607/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [85, 49, 108, 64, 61, 39, 53], ⟨78, true, (73613/250000)⟩⟩]
def state90 : List Endpoint := [⟨78, true, (73613/250000)⟩, ⟨67, true, (202607/1000000)⟩, ⟨37, true, (444113/1000000)⟩, ⟨279, true, (20541/125000)⟩, ⟨456, true, (270929/1000000)⟩, ⟨378, true, (236153/1000000)⟩, ⟨268, true, (97413/1000000)⟩, ⟨167, false, (11783/40000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨78, true, (73613/250000)⟩, ⟨67, true, (202607/1000000)⟩, ⟨37, true, (444113/1000000)⟩, ⟨279, true, (20541/125000)⟩, ⟨456, true, (270929/1000000)⟩, ⟨378, true, (236153/1000000)⟩, ⟨268, true, (97413/1000000)⟩, ⟨167, false, (11783/40000)⟩, ⟨269, true, (36159/250000)⟩, ⟨26, true, (51441/500000)⟩, ⟨689, true, (423517/1000000)⟩, ⟨478, true, (113107/1000000)⟩, ⟨367, false, (203697/1000000)⟩, ⟨179, true, (122903/1000000)⟩, ⟨679, true, (13913/125000)⟩, ⟨468, true, (118931/1000000)⟩, ⟨356, true, (209473/1000000)⟩, ⟨346, true, (18301/125000)⟩, ⟨47, false, (82833/200000)⟩, ⟨369, false, (55229/200000)⟩, ⟨69, true, (50417/200000)⟩, ⟨16, true, (200337/1000000)⟩, ⟨467, true, (193351/1000000)⟩, ⟨345, false, (474271/1000000)⟩, ⟨134, false, (328853/500000)⟩, ⟨589, true, (145189/1000000)⟩, ⟨17, true, (35963/200000)⟩, ⟨29, true, (80729/500000)⟩, ⟨145, true, (171147/500000)⟩, ⟨139, false, (128973/250000)⟩, ⟨137, false, (204109/500000)⟩, ⟨135, true, (525729/1000000)⟩, ⟨37, false, (544773/1000000)⟩, ⟨25, true, (214401/500000)⟩, ⟨79, true, (34477/200000)⟩, ⟨168, true, (130047/500000)⟩, ⟨157, true, (50717/500000)⟩, ⟨137, true, (29933/125000)⟩, ⟨59, true, (90807/500000)⟩, ⟨369, true, (37851/250000)⟩, ⟨178, true, (15757/125000)⟩, ⟨46, true, (27883/200000)⟩, ⟨479, true, (12373/125000)⟩, ⟨489, true, (58549/500000)⟩, ⟨248, true, (6181/50000)⟩, ⟨578, true, (6749/40000)⟩, ⟨47, true, (9197/40000)⟩, ⟨457, true, (7393/50000)⟩, ⟨15, true, (178059/1000000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨368, true, (130139/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨149, false, (18538284129/40000000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 37, 43, 46, 48, 49, 50, 51, 52, 53, 55, 57, 58, 60, 61, 63, 64, 65, 70, 75, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [53, 36, 76, 47, 17, 16, 80], ⟨367, true, (62603/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 14, 43, 77, 16, 36, 11], ⟨678, true, (1051/5000)⟩⟩, ⟨.polynomial 0, [1, 76], ⟨35, true, (11329/15625)⟩⟩, ⟨.polynomial 68, [87, 17], ⟨249, true, (355577/500000)⟩⟩, ⟨.polynomial 69, [88, 18], ⟨289, true, (355577/500000)⟩⟩, ⟨.polynomial 102, [14, 46, 92], ⟨24, true, (335297/1000000)⟩⟩, ⟨.polynomial 103, [99, 47, 23], ⟨34, true, (378823/1000000)⟩⟩, ⟨.polynomial 115, [76, 9, 99], ⟨357, false, (285491/1000000)⟩⟩]
def state91 : List Endpoint := [⟨357, false, (285491/1000000)⟩, ⟨34, true, (378823/1000000)⟩, ⟨24, true, (335297/1000000)⟩, ⟨289, true, (355577/500000)⟩, ⟨249, true, (355577/500000)⟩, ⟨35, true, (11329/15625)⟩, ⟨678, true, (1051/5000)⟩, ⟨367, true, (62603/500000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 71, [101, 29, 88], ⟨13, true, (386337/1000000)⟩⟩, ⟨.polynomial 73, [102, 29, 48], ⟨39, true, (496489/1000000)⟩⟩, ⟨.polynomial 75, [102, 11, 84], ⟨56, true, (388607/1000000)⟩⟩, ⟨.polynomial 104, [103, 11, 56], ⟨58, true, (556177/1000000)⟩⟩, ⟨.polynomial 105, [12, 46, 84], ⟨89, true, (559837/1000000)⟩⟩, ⟨.polynomial 106, [102, 97, 12], ⟨237, true, (155603/500000)⟩⟩, ⟨.polynomial 76, [103, 22, 53], ⟨239, true, (4863/12500)⟩⟩, ⟨.polynomial 3, [102, 101, 19], ⟨245, true, (456929/1000000)⟩⟩]
def state92 : List Endpoint := [⟨245, true, (456929/1000000)⟩, ⟨239, true, (4863/12500)⟩, ⟨237, true, (155603/500000)⟩, ⟨89, true, (559837/1000000)⟩, ⟨58, true, (556177/1000000)⟩, ⟨56, true, (388607/1000000)⟩, ⟨39, true, (496489/1000000)⟩, ⟨13, true, (386337/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 4, [103, 100, 38], ⟨247, true, (379351/1000000)⟩⟩, ⟨.polynomial 77, [101, 23, 15], ⟨278, true, (400613/1000000)⟩⟩, ⟨.polynomial 7, [23, 97, 90], ⟨389, true, (422153/1000000)⟩⟩, ⟨.polynomial 79, [95, 61, 32], ⟨149, true, (314887/1000000)⟩⟩, ⟨.polynomial 81, [60, 33, 92], ⟨189, true, (341959/1000000)⟩⟩, ⟨.polynomial 116, [12, 10, 114, 69, 90], ⟨16, true, (2533/12500)⟩⟩, ⟨.polynomial 82, [19, 113, 13, 60, 89], ⟨15, true, (181019/1000000)⟩⟩, ⟨.polynomial 117, [116, 61, 13, 12, 92], ⟨69, true, (255079/1000000)⟩⟩]
def state93 : List Endpoint := [⟨69, true, (255079/1000000)⟩, ⟨15, true, (181019/1000000)⟩, ⟨16, true, (2533/12500)⟩, ⟨189, true, (341959/1000000)⟩, ⟨149, true, (314887/1000000)⟩, ⟨389, true, (422153/1000000)⟩, ⟨278, true, (400613/1000000)⟩, ⟨247, true, (379351/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 107, [18, 110, 57, 111, 86], ⟨26, true, (102987/1000000)⟩⟩, ⟨.polynomial 83, [112, 28, 21, 109, 76], ⟨269, true, (18087/125000)⟩⟩, ⟨.polynomial 84, [113, 21, 70, 0, 87], ⟨268, true, (48727/500000)⟩⟩, ⟨.polynomial 13, [20, 107, 120, 110, 95], ⟨346, true, (146463/1000000)⟩⟩, ⟨.polynomial 14, [25, 108, 121, 59, 96], ⟨356, true, (41907/200000)⟩⟩, ⟨.polynomial 18, [112, 107, 110, 57, 52], ⟨148, true, (41069/250000)⟩⟩, ⟨.polynomial 21, [21, 10, 121, 113, 59], ⟨14, true, (325127/1000000)⟩⟩, ⟨.polynomial 108, [33, 116, 123, 17, 23], ⟨27, true, (7689/31250)⟩⟩]
def state94 : List Endpoint := [⟨27, true, (7689/31250)⟩, ⟨14, true, (325127/1000000)⟩, ⟨148, true, (41069/250000)⟩, ⟨356, true, (41907/200000)⟩, ⟨346, true, (146463/1000000)⟩, ⟨268, true, (48727/500000)⟩, ⟨269, true, (18087/125000)⟩, ⟨26, true, (102987/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨27, true, (7689/31250)⟩, ⟨14, true, (325127/1000000)⟩, ⟨148, true, (41069/250000)⟩, ⟨356, true, (41907/200000)⟩, ⟨346, true, (146463/1000000)⟩, ⟨268, true, (48727/500000)⟩, ⟨269, true, (18087/125000)⟩, ⟨26, true, (102987/1000000)⟩, ⟨69, true, (255079/1000000)⟩, ⟨15, true, (181019/1000000)⟩, ⟨16, true, (2533/12500)⟩, ⟨189, true, (341959/1000000)⟩, ⟨149, true, (314887/1000000)⟩, ⟨389, true, (422153/1000000)⟩, ⟨278, true, (400613/1000000)⟩, ⟨247, true, (379351/1000000)⟩, ⟨245, true, (456929/1000000)⟩, ⟨239, true, (4863/12500)⟩, ⟨237, true, (155603/500000)⟩, ⟨89, true, (559837/1000000)⟩, ⟨58, true, (556177/1000000)⟩, ⟨56, true, (388607/1000000)⟩, ⟨39, true, (496489/1000000)⟩, ⟨13, true, (386337/1000000)⟩, ⟨34, true, (378823/1000000)⟩, ⟨289, true, (355577/500000)⟩, ⟨249, true, (355577/500000)⟩, ⟨35, true, (11329/15625)⟩, ⟨78, true, (73613/250000)⟩, ⟨67, true, (202607/1000000)⟩, ⟨37, true, (444113/1000000)⟩, ⟨456, true, (270929/1000000)⟩, ⟨378, true, (236153/1000000)⟩, ⟨167, false, (11783/40000)⟩, ⟨478, true, (113107/1000000)⟩, ⟨367, false, (203697/1000000)⟩, ⟨179, true, (122903/1000000)⟩, ⟨468, true, (118931/1000000)⟩, ⟨47, false, (82833/200000)⟩, ⟨369, false, (55229/200000)⟩, ⟨134, false, (328853/500000)⟩, ⟨589, true, (145189/1000000)⟩, ⟨17, true, (35963/200000)⟩, ⟨29, true, (80729/500000)⟩, ⟨137, false, (204109/500000)⟩, ⟨37, false, (544773/1000000)⟩, ⟨25, true, (214401/500000)⟩, ⟨137, true, (29933/125000)⟩, ⟨489, true, (58549/500000)⟩, ⟨47, true, (9197/40000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨368, true, (130139/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 32, 33, 34, 36, 37, 39, 43, 44, 45, 47, 50, 51, 56, 57, 58, 59, 62, 64, 65, 69, 75, 78, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 108, [30, 85, 92, 18, 71], ⟨357, true, (7423/40000)⟩⟩, ⟨.polynomial 87, [50, 86, 93, 16, 72], ⟨457, true, (74847/500000)⟩⟩, ⟨.polynomial 109, [2, 78, 44, 17, 61], ⟨47, true, (117053/500000)⟩⟩, ⟨.polynomial 88, [95, 17, 31, 88, 74], ⟨578, true, (170771/1000000)⟩⟩, ⟨.polynomial 24, [54, 82, 24, 85, 59], ⟨48, true, (36153/200000)⟩⟩, ⟨.polynomial 25, [93, 53, 30, 86, 59], ⟨248, true, (3867/31250)⟩⟩, ⟨.polynomial 110, [87, 47, 19, 84, 61], ⟨489, true, (117567/1000000)⟩⟩, ⟨.polynomial 26, [50, 19, 98, 33, 72], ⟨129, true, (143087/1000000)⟩⟩]
def state95 : List Endpoint := [⟨129, true, (143087/1000000)⟩, ⟨489, true, (117567/1000000)⟩, ⟨248, true, (3867/31250)⟩, ⟨48, true, (36153/200000)⟩, ⟨578, true, (170771/1000000)⟩, ⟨47, true, (117053/500000)⟩, ⟨457, true, (74847/500000)⟩, ⟨357, true, (7423/40000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 27, [25, 80, 33, 87, 62], ⟨279, true, (164373/1000000)⟩⟩, ⟨.polynomial 89, [35, 81, 0, 2, 65], ⟨479, true, (99121/1000000)⟩⟩, ⟨.polynomial 118, [47, 56, 100, 26, 5, 96, 70], ⟨46, true, (140879/1000000)⟩⟩, ⟨.polynomial 111, [34, 95, 58, 18, 53, 100, 56], ⟨126, true, (141919/1000000)⟩⟩, ⟨.polynomial 33, [88, 37, 46, 4, 14, 3, 73], ⟨178, true, (126797/1000000)⟩⟩, ⟨.polynomial 90, [24, 106, 32, 93, 104, 64, 52], ⟨18, true, (173767/500000)⟩⟩, ⟨.polynomial 91, [25, 103, 39, 94, 6, 65, 72], ⟨369, true, (151727/1000000)⟩⟩, ⟨.polynomial 112, [24, 94, 90, 45, 106, 14, 59], ⟨59, true, (92347/500000)⟩⟩]
def state96 : List Endpoint := [⟨59, true, (92347/500000)⟩, ⟨369, true, (151727/1000000)⟩, ⟨18, true, (173767/500000)⟩, ⟨178, true, (126797/1000000)⟩, ⟨126, true, (141919/1000000)⟩, ⟨46, true, (140879/1000000)⟩, ⟨479, true, (99121/1000000)⟩, ⟨279, true, (164373/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 121, [2, 95, 27, 46, 107, 48, 80], ⟨137, true, (60511/250000)⟩⟩, ⟨.polynomial 92, [40, 7, 108, 99, 39, 93, 55], ⟨139, true, (8293/31250)⟩⟩, ⟨.polynomial 113, [41, 91, 0, 110, 109, 17, 85], ⟨157, true, (102443/1000000)⟩⟩, ⟨.polynomial 125, [43, 55, 20, 98, 42, 9, 59], ⟨79, true, (87493/500000)⟩⟩, ⟨.polynomial 94, [27, 9, 107], ⟨24, true, (168433/500000)⟩⟩, ⟨.polynomial 45, [21, 113, 106], ⟨25, true, (27003/62500)⟩⟩, ⟨.polynomial 95, [115, 11, 26], ⟨34, true, (190171/500000)⟩⟩, ⟨.polynomial 46, [92, 115, 22], ⟨37, false, (544029/1000000)⟩⟩]
def state97 : List Endpoint := [⟨37, false, (544029/1000000)⟩, ⟨34, true, (190171/500000)⟩, ⟨25, true, (27003/62500)⟩, ⟨24, true, (168433/500000)⟩, ⟨79, true, (87493/500000)⟩, ⟨157, true, (102443/1000000)⟩, ⟨139, true, (8293/31250)⟩, ⟨137, true, (60511/250000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 47, [117, 34, 104], ⟨13, true, (2429/6250)⟩⟩, ⟨.polynomial 48, [118, 33, 10], ⟨39, true, (249903/500000)⟩⟩, ⟨.polynomial 126, [23, 6, 16], ⟨49, true, (508213/1000000)⟩⟩, ⟨.polynomial 119, [119, 55, 23], ⟨58, true, (558223/1000000)⟩⟩, ⟨.polynomial 53, [117, 34, 13], ⟨239, true, (389423/1000000)⟩⟩, ⟨.polynomial 97, [111, 108, 19], ⟨349, true, (465693/1000000)⟩⟩, ⟨.polynomial 122, [29, 13, 11], ⟨135, true, (265031/500000)⟩⟩, ⟨.polynomial 58, [30, 110, 104], ⟨359, true, (14863/40000)⟩⟩]
def state98 : List Endpoint := [⟨359, true, (14863/40000)⟩, ⟨135, true, (265031/500000)⟩, ⟨349, true, (465693/1000000)⟩, ⟨239, true, (389423/1000000)⟩, ⟨58, true, (558223/1000000)⟩, ⟨49, true, (508213/1000000)⟩, ⟨39, true, (249903/500000)⟩, ⟨13, true, (2429/6250)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨359, true, (14863/40000)⟩, ⟨135, true, (265031/500000)⟩, ⟨349, true, (465693/1000000)⟩, ⟨239, true, (389423/1000000)⟩, ⟨58, true, (558223/1000000)⟩, ⟨49, true, (508213/1000000)⟩, ⟨39, true, (249903/500000)⟩, ⟨13, true, (2429/6250)⟩, ⟨37, false, (544029/1000000)⟩, ⟨34, true, (190171/500000)⟩, ⟨25, true, (27003/62500)⟩, ⟨24, true, (168433/500000)⟩, ⟨79, true, (87493/500000)⟩, ⟨157, true, (102443/1000000)⟩, ⟨137, true, (60511/250000)⟩, ⟨59, true, (92347/500000)⟩, ⟨369, true, (151727/1000000)⟩, ⟨18, true, (173767/500000)⟩, ⟨178, true, (126797/1000000)⟩, ⟨126, true, (141919/1000000)⟩, ⟨46, true, (140879/1000000)⟩, ⟨479, true, (99121/1000000)⟩, ⟨279, true, (164373/1000000)⟩, ⟨489, true, (117567/1000000)⟩, ⟨248, true, (3867/31250)⟩, ⟨48, true, (36153/200000)⟩, ⟨578, true, (170771/1000000)⟩, ⟨47, true, (117053/500000)⟩, ⟨457, true, (74847/500000)⟩, ⟨357, true, (7423/40000)⟩, ⟨27, true, (7689/31250)⟩, ⟨148, true, (41069/250000)⟩, ⟨356, true, (41907/200000)⟩, ⟨268, true, (48727/500000)⟩, ⟨26, true, (102987/1000000)⟩, ⟨15, true, (181019/1000000)⟩, ⟨389, true, (422153/1000000)⟩, ⟨247, true, (379351/1000000)⟩, ⟨245, true, (456929/1000000)⟩, ⟨56, true, (388607/1000000)⟩, ⟨289, true, (355577/500000)⟩, ⟨249, true, (355577/500000)⟩, ⟨35, true, (11329/15625)⟩, ⟨67, true, (202607/1000000)⟩, ⟨37, true, (444113/1000000)⟩, ⟨456, true, (270929/1000000)⟩, ⟨167, false, (11783/40000)⟩, ⟨478, true, (113107/1000000)⟩, ⟨367, false, (203697/1000000)⟩, ⟨179, true, (122903/1000000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨368, true, (130139/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨279, false, (685447/2000000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 39, 41, 45, 47, 48, 53, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 98, [80, 48, 46], ⟨137, false, (50659/125000)⟩⟩, ⟨.polynomial 60, [29, 77, 14], ⟨145, true, (345137/1000000)⟩⟩, ⟨.polynomial 100, [78, 23, 51], ⟨149, true, (19689/62500)⟩⟩, ⟨.polynomial 61, [21, 52, 75], ⟨189, true, (3427/10000)⟩⟩, ⟨.polynomial 64, [34, 61], ⟨29, true, (163617/1000000)⟩⟩, ⟨.polynomial 65, [12, 13], ⟨17, true, (90981/500000)⟩⟩, ⟨.polynomial 101, [6, 60], ⟨589, true, (3637/25000)⟩⟩, ⟨.polynomial 124, [5], ⟨134, false, (654863/1000000)⟩⟩]
def state99 : List Endpoint := [⟨134, false, (654863/1000000)⟩, ⟨589, true, (3637/25000)⟩, ⟨17, true, (90981/500000)⟩, ⟨29, true, (163617/1000000)⟩, ⟨189, true, (3427/10000)⟩, ⟨149, true, (19689/62500)⟩, ⟨145, true, (345137/1000000)⟩, ⟨137, false, (50659/125000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 123, [9], ⟨345, false, (234969/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 42, 99, 43, 36, 46, 56], ⟨467, true, (12193/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [79, 42, 49, 103, 17, 45], ⟨16, true, (102031/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [80, 43, 50, 104, 17, 26], ⟨69, true, (128497/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [81, 44, 51, 105, 79, 12], ⟨369, false, (136541/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,4, true⟩, [82, 42, 105, 57, 22, 79], ⟨47, false, (103333/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [82, 94, 3, 107, 83, 49], ⟨56, false, (516669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [83, 95, 4, 108, 24, 98], ⟨346, true, (146717/1000000)⟩⟩]
def state100 : List Endpoint := [⟨346, true, (146717/1000000)⟩, ⟨56, false, (516669/1000000)⟩, ⟨47, false, (103333/250000)⟩, ⟨369, false, (136541/500000)⟩, ⟨69, true, (128497/500000)⟩, ⟨16, true, (102031/500000)⟩, ⟨467, true, (12193/62500)⟩, ⟨345, false, (234969/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [84, 96, 5, 109, 58, 17], ⟨356, true, (210261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [85, 97, 6, 110, 42, 98, 48], ⟨468, true, (119643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 98, 7, 111, 30, 97, 67], ⟨679, true, (1746/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [85, 47, 111, 46, 110, 16, 94], ⟨179, true, (30731/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 94, 63, 112, 45, 98, 2], ⟨478, true, (113593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [84, 101, 40, 110, 62, 23, 18], ⟨469, true, (105003/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 102, 41, 111, 62, 58, 18], ⟨689, true, (212411/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [85, 68, 109, 110, 34, 33], ⟨26, true, (25909/250000)⟩⟩]
def state101 : List Endpoint := [⟨26, true, (25909/250000)⟩, ⟨689, true, (212411/500000)⟩, ⟨469, true, (105003/250000)⟩, ⟨478, true, (113593/1000000)⟩, ⟨179, true, (30731/250000)⟩, ⟨679, true, (1746/15625)⟩, ⟨468, true, (119643/1000000)⟩, ⟨356, true, (210261/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [76, 14, 108, 111, 65, 46], ⟨269, true, (2261/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [86, 3, 0, 112, 49, 65], ⟨268, true, (24369/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 47, 48, 63, 114, 107, 62], ⟨378, true, (237821/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 4, 2, 1, 65, 105, 104], ⟨456, true, (54463/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [82, 100, 107, 1, 31, 68], ⟨279, true, (164431/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [82, 42, 105, 57, 38, 71, 36], ⟨37, true, (55793/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [83, 43, 106, 58, 50, 69, 19], ⟨67, true, (25661/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [84, 44, 107, 59, 56, 35, 48], ⟨78, true, (14991/50000)⟩⟩]
def state102 : List Endpoint := [⟨78, true, (14991/50000)⟩, ⟨67, true, (25661/125000)⟩, ⟨37, true, (55793/125000)⟩, ⟨279, true, (164431/1000000)⟩, ⟨456, true, (54463/200000)⟩, ⟨378, true, (237821/1000000)⟩, ⟨268, true, (24369/250000)⟩, ⟨269, true, (2261/15625)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨78, true, (14991/50000)⟩, ⟨67, true, (25661/125000)⟩, ⟨37, true, (55793/125000)⟩, ⟨279, true, (164431/1000000)⟩, ⟨456, true, (54463/200000)⟩, ⟨378, true, (237821/1000000)⟩, ⟨269, true, (2261/15625)⟩, ⟨26, true, (25909/250000)⟩, ⟨689, true, (212411/500000)⟩, ⟨478, true, (113593/1000000)⟩, ⟨179, true, (30731/250000)⟩, ⟨679, true, (1746/15625)⟩, ⟨468, true, (119643/1000000)⟩, ⟨356, true, (210261/1000000)⟩, ⟨346, true, (146717/1000000)⟩, ⟨47, false, (103333/250000)⟩, ⟨369, false, (136541/500000)⟩, ⟨69, true, (128497/500000)⟩, ⟨16, true, (102031/500000)⟩, ⟨467, true, (12193/62500)⟩, ⟨345, false, (234969/500000)⟩, ⟨134, false, (654863/1000000)⟩, ⟨589, true, (3637/25000)⟩, ⟨17, true, (90981/500000)⟩, ⟨29, true, (163617/1000000)⟩, ⟨145, true, (345137/1000000)⟩, ⟨137, false, (50659/125000)⟩, ⟨135, true, (265031/500000)⟩, ⟨49, true, (508213/1000000)⟩, ⟨37, false, (544029/1000000)⟩, ⟨25, true, (27003/62500)⟩, ⟨79, true, (87493/500000)⟩, ⟨157, true, (102443/1000000)⟩, ⟨137, true, (60511/250000)⟩, ⟨59, true, (92347/500000)⟩, ⟨369, true, (151727/1000000)⟩, ⟨178, true, (126797/1000000)⟩, ⟨46, true, (140879/1000000)⟩, ⟨479, true, (99121/1000000)⟩, ⟨489, true, (117567/1000000)⟩, ⟨248, true, (3867/31250)⟩, ⟨578, true, (170771/1000000)⟩, ⟨47, true, (117053/500000)⟩, ⟨457, true, (74847/500000)⟩, ⟨15, true, (181019/1000000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨368, true, (130139/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨127, false, (48640011089/125000000000)⟩, ⟨258, false, (9787060427/12500000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨49, false, (16350639403/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 37, 40, 42, 44, 45, 46, 47, 48, 50, 52, 53, 55, 56, 58, 59, 60, 67, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [48, 32, 70, 43, 14, 13, 73], ⟨367, true, (125521/1000000)⟩⟩, ⟨.polynomial 0, [0, 69], ⟨35, true, (725371/1000000)⟩⟩, ⟨.polynomial 68, [79, 13], ⟨249, true, (355797/500000)⟩⟩, ⟨.polynomial 69, [80, 14], ⟨289, true, (355797/500000)⟩⟩, ⟨.polynomial 102, [11, 41, 84], ⟨24, true, (67503/200000)⟩⟩, ⟨.polynomial 103, [91, 42, 19], ⟨34, true, (95149/250000)⟩⟩, ⟨.polynomial 115, [69, 8, 91], ⟨357, false, (14163/50000)⟩⟩, ⟨.polynomial 71, [93, 25, 80], ⟨13, true, (195031/500000)⟩⟩]
def state103 : List Endpoint := [⟨13, true, (195031/500000)⟩, ⟨357, false, (14163/50000)⟩, ⟨34, true, (95149/250000)⟩, ⟨24, true, (67503/200000)⟩, ⟨289, true, (355797/500000)⟩, ⟨249, true, (355797/500000)⟩, ⟨35, true, (725371/1000000)⟩, ⟨367, true, (125521/1000000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 73, [94, 25, 43], ⟨39, true, (501721/1000000)⟩⟩, ⟨.polynomial 75, [94, 10, 77], ⟨56, true, (48911/125000)⟩⟩, ⟨.polynomial 104, [95, 10, 51], ⟨58, true, (563591/1000000)⟩⟩, ⟨.polynomial 105, [11, 42, 77], ⟨89, true, (283903/500000)⟩⟩, ⟨.polynomial 106, [94, 89, 11], ⟨237, true, (311521/1000000)⟩⟩, ⟨.polynomial 76, [95, 19, 48], ⟨239, true, (389431/1000000)⟩⟩, ⟨.polynomial 3, [94, 93, 18], ⟨245, true, (91663/200000)⟩⟩, ⟨.polynomial 4, [95, 92, 34], ⟨247, true, (11909/31250)⟩⟩]
def state104 : List Endpoint := [⟨247, true, (11909/31250)⟩, ⟨245, true, (91663/200000)⟩, ⟨239, true, (389431/1000000)⟩, ⟨237, true, (311521/1000000)⟩, ⟨89, true, (283903/500000)⟩, ⟨58, true, (563591/1000000)⟩, ⟨56, true, (48911/125000)⟩, ⟨39, true, (501721/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 7, [21, 88, 82], ⟨389, true, (423821/1000000)⟩⟩, ⟨.polynomial 79, [87, 55, 27], ⟨149, true, (63009/200000)⟩⟩, ⟨.polynomial 81, [54, 28, 84], ⟨189, true, (342721/1000000)⟩⟩, ⟨.polynomial 116, [11, 9, 105, 63, 82], ⟨16, true, (41201/200000)⟩⟩, ⟨.polynomial 82, [18, 104, 12, 54, 81], ⟨15, true, (22941/125000)⟩⟩, ⟨.polynomial 107, [16, 100, 51, 101, 77], ⟨26, true, (103723/1000000)⟩⟩, ⟨.polynomial 83, [102, 25, 19, 99, 69], ⟨269, true, (72393/500000)⟩⟩, ⟨.polynomial 84, [103, 19, 63, 0, 78], ⟨268, true, (19507/200000)⟩⟩]
def state105 : List Endpoint := [⟨268, true, (19507/200000)⟩, ⟨269, true, (72393/500000)⟩, ⟨26, true, (103723/1000000)⟩, ⟨15, true, (22941/125000)⟩, ⟨16, true, (41201/200000)⟩, ⟨189, true, (342721/1000000)⟩, ⟨149, true, (63009/200000)⟩, ⟨389, true, (423821/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 13, [18, 97, 110, 100, 86], ⟨346, true, (3669/25000)⟩⟩, ⟨.polynomial 14, [23, 98, 111, 52, 87], ⟨356, true, (105157/500000)⟩⟩, ⟨.polynomial 18, [102, 97, 100, 51, 46], ⟨148, true, (166353/1000000)⟩⟩, ⟨.polynomial 108, [29, 105, 112, 14, 20], ⟨27, true, (124411/500000)⟩⟩, ⟨.polynomial 108, [30, 106, 113, 15, 93], ⟨357, true, (186201/1000000)⟩⟩, ⟨.polynomial 87, [71, 107, 114, 13, 94], ⟨457, true, (37787/250000)⟩⟩, ⟨.polynomial 109, [2, 100, 53, 14, 83], ⟨47, true, (118837/500000)⟩⟩, ⟨.polynomial 127, [116, 64, 54, 2, 60], ⟨157, true, (20731/200000)⟩⟩]
def state106 : List Endpoint := [⟨157, true, (20731/200000)⟩, ⟨47, true, (118837/500000)⟩, ⟨457, true, (37787/250000)⟩, ⟨357, true, (186201/1000000)⟩, ⟨27, true, (124411/500000)⟩, ⟨148, true, (166353/1000000)⟩, ⟨356, true, (105157/500000)⟩, ⟨346, true, (3669/25000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 24, [77, 103, 21, 106, 82], ⟨48, true, (91151/500000)⟩⟩, ⟨.polynomial 25, [114, 72, 29, 107, 82], ⟨248, true, (3097/25000)⟩⟩, ⟨.polynomial 110, [108, 56, 17, 105, 84], ⟨489, true, (117973/1000000)⟩⟩, ⟨.polynomial 26, [59, 17, 119, 32, 94], ⟨129, true, (18/125)⟩⟩, ⟨.polynomial 27, [22, 102, 32, 108, 85], ⟨279, true, (82249/500000)⟩⟩, ⟨.polynomial 89, [34, 103, 0, 2, 88], ⟨479, true, (99263/1000000)⟩⟩, ⟨.polynomial 118, [50, 68, 121, 23, 5, 117, 92], ⟨46, true, (4441/31250)⟩⟩, ⟨.polynomial 111, [31, 116, 72, 17, 62, 121, 68], ⟨126, true, (143933/1000000)⟩⟩]
def state107 : List Endpoint := [⟨126, true, (143933/1000000)⟩, ⟨46, true, (4441/31250)⟩, ⟨479, true, (99263/1000000)⟩, ⟨279, true, (82249/500000)⟩, ⟨129, true, (18/125)⟩, ⟨489, true, (117973/1000000)⟩, ⟨248, true, (3097/25000)⟩, ⟨48, true, (91151/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨126, true, (143933/1000000)⟩, ⟨46, true, (4441/31250)⟩, ⟨479, true, (99263/1000000)⟩, ⟨279, true, (82249/500000)⟩, ⟨129, true, (18/125)⟩, ⟨248, true, (3097/25000)⟩, ⟨48, true, (91151/500000)⟩, ⟨157, true, (20731/200000)⟩, ⟨47, true, (118837/500000)⟩, ⟨457, true, (37787/250000)⟩, ⟨357, true, (186201/1000000)⟩, ⟨27, true, (124411/500000)⟩, ⟨148, true, (166353/1000000)⟩, ⟨356, true, (105157/500000)⟩, ⟨346, true, (3669/25000)⟩, ⟨268, true, (19507/200000)⟩, ⟨269, true, (72393/500000)⟩, ⟨26, true, (103723/1000000)⟩, ⟨15, true, (22941/125000)⟩, ⟨16, true, (41201/200000)⟩, ⟨189, true, (342721/1000000)⟩, ⟨149, true, (63009/200000)⟩, ⟨389, true, (423821/1000000)⟩, ⟨247, true, (11909/31250)⟩, ⟨89, true, (283903/500000)⟩, ⟨56, true, (48911/125000)⟩, ⟨39, true, (501721/1000000)⟩, ⟨13, true, (195031/500000)⟩, ⟨34, true, (95149/250000)⟩, ⟨289, true, (355797/500000)⟩, ⟨249, true, (355797/500000)⟩, ⟨67, true, (25661/125000)⟩, ⟨37, true, (55793/125000)⟩, ⟨456, true, (54463/200000)⟩, ⟨378, true, (237821/1000000)⟩, ⟨689, true, (212411/500000)⟩, ⟨478, true, (113593/1000000)⟩, ⟨179, true, (30731/250000)⟩, ⟨47, false, (103333/250000)⟩, ⟨369, false, (136541/500000)⟩, ⟨134, false, (654863/1000000)⟩, ⟨137, false, (50659/125000)⟩, ⟨49, true, (508213/1000000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨368, true, (130139/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨89, false, (170341714957/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨28, false, (55733167743/125000000000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (547145011641/2000000000000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 30, 31, 32, 34, 36, 37, 41, 42, 44, 45, 48, 49, 50, 55, 56, 61, 66, 68, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 128, [21, 81, 79, 14, 42, 68, 39], ⟨14, true, (165173/500000)⟩⟩, ⟨.polynomial 90, [21, 82, 25, 69, 80, 45, 40], ⟨18, true, (177203/500000)⟩⟩, ⟨.polynomial 91, [22, 79, 31, 70, 6, 46, 52], ⟨369, true, (152027/1000000)⟩⟩, ⟨.polynomial 112, [21, 70, 67, 35, 82, 13, 44], ⟨59, true, (46817/250000)⟩⟩, ⟨.polynomial 121, [2, 71, 24, 36, 83, 38, 58], ⟨137, true, (15267/62500)⟩⟩, ⟨.polynomial 92, [32, 7, 84, 75, 31, 70, 43], ⟨139, true, (67029/250000)⟩⟩, ⟨.polynomial 93, [33, 41, 0, 84, 85, 50, 62], ⟨168, true, (266731/1000000)⟩⟩, ⟨.polynomial 125, [35, 44, 6, 74, 34, 9, 47], ⟨79, true, (4437/25000)⟩⟩]
def state108 : List Endpoint := [⟨79, true, (4437/25000)⟩, ⟨168, true, (266731/1000000)⟩, ⟨139, true, (67029/250000)⟩, ⟨137, true, (15267/62500)⟩, ⟨59, true, (46817/250000)⟩, ⟨369, true, (152027/1000000)⟩, ⟨18, true, (177203/500000)⟩, ⟨14, true, (165173/500000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 94, [25, 9, 83], ⟨24, true, (67767/200000)⟩⟩, ⟨.polynomial 45, [20, 89, 82], ⟨25, true, (217411/500000)⟩⟩, ⟨.polynomial 95, [91, 11, 24], ⟨34, true, (23867/62500)⟩⟩, ⟨.polynomial 46, [43, 91, 21], ⟨35, true, (145109/200000)⟩⟩, ⟨.polynomial 46, [70, 92, 22], ⟨37, false, (543403/1000000)⟩⟩, ⟨.polynomial 47, [94, 32, 81], ⟨13, true, (78401/200000)⟩⟩, ⟨.polynomial 126, [22, 6, 16], ⟨49, true, (514417/1000000)⟩⟩, ⟨.polynomial 53, [92, 31, 12], ⟨239, true, (389813/1000000)⟩⟩]
def state109 : List Endpoint := [⟨239, true, (389813/1000000)⟩, ⟨49, true, (514417/1000000)⟩, ⟨13, true, (78401/200000)⟩, ⟨37, false, (543403/1000000)⟩, ⟨35, true, (145109/200000)⟩, ⟨34, true, (23867/62500)⟩, ⟨25, true, (217411/500000)⟩, ⟨24, true, (67767/200000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 97, [86, 83, 18], ⟨349, true, (93167/200000)⟩⟩, ⟨.polynomial 122, [27, 12, 24], ⟨135, true, (33383/62500)⟩⟩, ⟨.polynomial 58, [28, 85, 80], ⟨359, true, (372201/1000000)⟩⟩, ⟨.polynomial 60, [28, 84, 26], ⟨145, true, (347803/1000000)⟩⟩, ⟨.polynomial 100, [85, 22, 57], ⟨149, true, (315187/1000000)⟩⟩, ⟨.polynomial 65, [7, 8], ⟨17, true, (183777/1000000)⟩⟩, ⟨.polynomial 101, [3, 69], ⟨589, true, (5829/40000)⟩⟩, ⟨.polynomial 124, [3], ⟨134, false, (652197/1000000)⟩⟩]
def state110 : List Endpoint := [⟨134, false, (652197/1000000)⟩, ⟨589, true, (5829/40000)⟩, ⟨17, true, (183777/1000000)⟩, ⟨149, true, (315187/1000000)⟩, ⟨145, true, (347803/1000000)⟩, ⟨359, true, (372201/1000000)⟩, ⟨135, true, (33383/62500)⟩, ⟨349, true, (93167/200000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 39, 102, 41, 32, 47, 60], ⟨467, true, (196531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [83, 38, 50, 106, 11, 43], ⟨16, true, (207213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [84, 39, 51, 107, 82, 7], ⟨369, false, (135267/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [84, 95, 1, 108, 85, 45], ⟨56, false, (516249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [85, 96, 2, 109, 17, 99], ⟨346, true, (73487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [86, 97, 3, 110, 17, 11], ⟨356, true, (13189/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 98, 4, 111, 36, 99, 42], ⟨468, true, (15031/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 99, 5, 112, 23, 98, 68], ⟨679, true, (22433/200000)⟩⟩]
def state111 : List Endpoint := [⟨679, true, (22433/200000)⟩, ⟨468, true, (15031/125000)⟩, ⟨356, true, (13189/62500)⟩, ⟨346, true, (73487/500000)⟩, ⟨56, false, (516249/1000000)⟩, ⟨369, false, (135267/500000)⟩, ⟨16, true, (207213/1000000)⟩, ⟨467, true, (196531/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨679, true, (22433/200000)⟩, ⟨468, true, (15031/125000)⟩, ⟨356, true, (13189/62500)⟩, ⟨346, true, (73487/500000)⟩, ⟨56, false, (516249/1000000)⟩, ⟨369, false, (135267/500000)⟩, ⟨16, true, (207213/1000000)⟩, ⟨467, true, (196531/1000000)⟩, ⟨134, false, (652197/1000000)⟩, ⟨589, true, (5829/40000)⟩, ⟨17, true, (183777/1000000)⟩, ⟨149, true, (315187/1000000)⟩, ⟨135, true, (33383/62500)⟩, ⟨349, true, (93167/200000)⟩, ⟨239, true, (389813/1000000)⟩, ⟨49, true, (514417/1000000)⟩, ⟨13, true, (78401/200000)⟩, ⟨37, false, (543403/1000000)⟩, ⟨35, true, (145109/200000)⟩, ⟨34, true, (23867/62500)⟩, ⟨25, true, (217411/500000)⟩, ⟨24, true, (67767/200000)⟩, ⟨168, true, (266731/1000000)⟩, ⟨137, true, (15267/62500)⟩, ⟨59, true, (46817/250000)⟩, ⟨369, true, (152027/1000000)⟩, ⟨126, true, (143933/1000000)⟩, ⟨46, true, (4441/31250)⟩, ⟨479, true, (99263/1000000)⟩, ⟨279, true, (82249/500000)⟩, ⟨248, true, (3097/25000)⟩, ⟨48, true, (91151/500000)⟩, ⟨157, true, (20731/200000)⟩, ⟨47, true, (118837/500000)⟩, ⟨457, true, (37787/250000)⟩, ⟨357, true, (186201/1000000)⟩, ⟨15, true, (22941/125000)⟩, ⟨389, true, (423821/1000000)⟩, ⟨247, true, (11909/31250)⟩, ⟨56, true, (48911/125000)⟩, ⟨289, true, (355797/500000)⟩, ⟨249, true, (355797/500000)⟩, ⟨67, true, (25661/125000)⟩, ⟨456, true, (54463/200000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨145, false, (126134094559/250000000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨128, false, (153644864101/200000000000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (277282647889/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 50, 54, 55, 57, 61, 62, 63, 65, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [54, 34, 77, 33, 76, 11, 62], ⟨179, true, (61473/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 62, 43, 78, 32, 65, 2], ⟨478, true, (22799/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 68, 28, 76, 43, 15, 13], ⟨469, true, (420763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [55, 46, 74, 75, 24, 23], ⟨26, true, (4171/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [49, 11, 73, 76, 45, 33], ⟨269, true, (144797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [56, 2, 0, 77, 35, 45], ⟨268, true, (97559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 34, 35, 44, 79, 73, 43], ⟨378, true, (119611/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [57, 29, 1, 33, 45, 70, 5], ⟨467, true, (196959/1000000)⟩⟩]
def state112 : List Endpoint := [⟨467, true, (196959/1000000)⟩, ⟨378, true, (119611/500000)⟩, ⟨268, true, (97559/1000000)⟩, ⟨269, true, (144797/1000000)⟩, ⟨26, true, (4171/40000)⟩, ⟨469, true, (420763/1000000)⟩, ⟨478, true, (22799/200000)⟩, ⟨179, true, (61473/500000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [55, 67, 73, 1, 22, 48], ⟨279, true, (32911/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 41, 72, 43, 28, 27, 25], ⟨37, true, (7004/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 42, 73, 44, 37, 49, 16], ⟨67, true, (25943/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [57, 43, 74, 45, 14, 13, 77], ⟨367, true, (125843/1000000)⟩⟩, ⟨.polynomial 68, [81, 12], ⟨249, true, (142403/200000)⟩⟩, ⟨.polynomial 69, [82, 13], ⟨289, true, (142403/200000)⟩⟩, ⟨.polynomial 102, [10, 41, 86], ⟨24, true, (339387/1000000)⟩⟩, ⟨.polynomial 103, [93, 42, 18], ⟨34, true, (191043/500000)⟩⟩]
def state113 : List Endpoint := [⟨34, true, (191043/500000)⟩, ⟨24, true, (339387/1000000)⟩, ⟨289, true, (142403/200000)⟩, ⟨249, true, (142403/200000)⟩, ⟨367, true, (125843/1000000)⟩, ⟨67, true, (25943/125000)⟩, ⟨37, true, (7004/15625)⟩, ⟨279, true, (32911/200000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨34, true, (191043/500000)⟩, ⟨24, true, (339387/1000000)⟩, ⟨289, true, (142403/200000)⟩, ⟨249, true, (142403/200000)⟩, ⟨367, true, (125843/1000000)⟩, ⟨67, true, (25943/125000)⟩, ⟨37, true, (7004/15625)⟩, ⟨279, true, (32911/200000)⟩, ⟨467, true, (196959/1000000)⟩, ⟨378, true, (119611/500000)⟩, ⟨269, true, (144797/1000000)⟩, ⟨179, true, (61473/500000)⟩, ⟨369, false, (135267/500000)⟩, ⟨16, true, (207213/1000000)⟩, ⟨134, false, (652197/1000000)⟩, ⟨589, true, (5829/40000)⟩, ⟨17, true, (183777/1000000)⟩, ⟨135, true, (33383/62500)⟩, ⟨49, true, (514417/1000000)⟩, ⟨37, false, (543403/1000000)⟩, ⟨25, true, (217411/500000)⟩, ⟨137, true, (15267/62500)⟩, ⟨59, true, (46817/250000)⟩, ⟨369, true, (152027/1000000)⟩, ⟨479, true, (99263/1000000)⟩, ⟨248, true, (3097/25000)⟩, ⟨47, true, (118837/500000)⟩, ⟨357, true, (186201/1000000)⟩, ⟨15, true, (22941/125000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨247, false, (562693/1000000)⟩, ⟨389, false, (622471129341/1000000000000)⟩, ⟨358, false, (89757480891/200000000000)⟩, ⟨289, false, (172439/200000)⟩, ⟨249, false, (172439/200000)⟩, ⟨245, false, (69/100)⟩, ⟨39, false, (760108247397/1000000000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨27, false, (151409196279/400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (123865905441/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 21, 22, 24, 25, 26, 28, 31, 33, 36, 39, 40, 41, 44, 46, 49, 51, 52, 60, 61, 63, 64, 65, 67, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.polynomial 115, [6, 56, 27], ⟨35, true, (727457/1000000)⟩⟩, ⟨.polynomial 115, [39, 7, 57], ⟨357, false, (70337/250000)⟩⟩, ⟨.polynomial 71, [59, 15, 48], ⟨13, true, (393213/1000000)⟩⟩, ⟨.polynomial 75, [59, 8, 45], ⟨56, true, (49193/125000)⟩⟩, ⟨.polynomial 106, [57, 53, 8], ⟨237, true, (311843/1000000)⟩⟩, ⟨.polynomial 76, [58, 15, 28], ⟨239, true, (6091/15625)⟩⟩, ⟨.polynomial 4, [58, 55, 14], ⟨247, true, (382959/1000000)⟩⟩, ⟨.polynomial 7, [16, 52, 47], ⟨389, true, (212611/500000)⟩⟩]
def state114 : List Endpoint := [⟨389, true, (212611/500000)⟩, ⟨247, true, (382959/1000000)⟩, ⟨239, true, (6091/15625)⟩, ⟨237, true, (311843/1000000)⟩, ⟨56, true, (49193/125000)⟩, ⟨13, true, (393213/1000000)⟩, ⟨357, false, (70337/250000)⟩, ⟨35, true, (727457/1000000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 79, [51, 32, 19], ⟨149, true, (315209/1000000)⟩⟩, ⟨.polynomial 116, [6, 5, 66, 37, 47], ⟨16, true, (104433/500000)⟩⟩, ⟨.polynomial 82, [9, 65, 7, 32, 46], ⟨15, true, (185881/1000000)⟩⟩, ⟨.polynomial 107, [12, 62, 31, 63, 46], ⟨26, true, (104349/1000000)⟩⟩, ⟨.polynomial 83, [64, 19, 15, 61, 42], ⟨269, true, (36219/250000)⟩⟩, ⟨.polynomial 84, [65, 15, 38, 0, 47], ⟨268, true, (6101/62500)⟩⟩, ⟨.polynomial 13, [14, 60, 71, 62, 51], ⟨346, true, (14701/100000)⟩⟩, ⟨.polynomial 14, [14, 61, 72, 32, 52], ⟨356, true, (13209/62500)⟩⟩]
def state115 : List Endpoint := [⟨356, true, (13209/62500)⟩, ⟨346, true, (14701/100000)⟩, ⟨268, true, (6101/62500)⟩, ⟨269, true, (36219/250000)⟩, ⟨26, true, (104349/1000000)⟩, ⟨15, true, (185881/1000000)⟩, ⟨16, true, (104433/500000)⟩, ⟨149, true, (315209/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 108, [22, 66, 72, 11, 14], ⟨27, true, (251251/1000000)⟩⟩, ⟨.polynomial 108, [23, 67, 73, 12, 56], ⟨357, true, (747/4000)⟩⟩, ⟨.polynomial 87, [44, 68, 74, 11, 57], ⟨457, true, (38121/250000)⟩⟩, ⟨.polynomial 127, [75, 40, 35, 1, 38], ⟨157, true, (104963/1000000)⟩⟩, ⟨.polynomial 110, [67, 35, 12, 64, 52], ⟨489, true, (59157/500000)⟩⟩, ⟨.polynomial 27, [15, 61, 23, 66, 52], ⟨279, true, (164619/1000000)⟩⟩, ⟨.polynomial 89, [25, 62, 0, 1, 55], ⟨479, true, (9939/100000)⟩⟩, ⟨.polynomial 111, [20, 72, 44, 11, 39, 76, 42], ⟨126, true, (29131/200000)⟩⟩]
def state116 : List Endpoint := [⟨126, true, (29131/200000)⟩, ⟨479, true, (9939/100000)⟩, ⟨279, true, (164619/1000000)⟩, ⟨489, true, (59157/500000)⟩, ⟨157, true, (104963/1000000)⟩, ⟨457, true, (38121/250000)⟩, ⟨357, true, (747/4000)⟩, ⟨27, true, (251251/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨126, true, (29131/200000)⟩, ⟨479, true, (9939/100000)⟩, ⟨279, true, (164619/1000000)⟩, ⟨157, true, (104963/1000000)⟩, ⟨457, true, (38121/250000)⟩, ⟨357, true, (747/4000)⟩, ⟨27, true, (251251/1000000)⟩, ⟨356, true, (13209/62500)⟩, ⟨346, true, (14701/100000)⟩, ⟨268, true, (6101/62500)⟩, ⟨26, true, (104349/1000000)⟩, ⟨15, true, (185881/1000000)⟩, ⟨16, true, (104433/500000)⟩, ⟨149, true, (315209/1000000)⟩, ⟨56, true, (49193/125000)⟩, ⟨13, true, (393213/1000000)⟩, ⟨357, false, (70337/250000)⟩, ⟨34, true, (191043/500000)⟩, ⟨289, true, (142403/200000)⟩, ⟨37, true, (7004/15625)⟩, ⟨179, true, (61473/500000)⟩, ⟨369, false, (135267/500000)⟩, ⟨134, false, (652197/1000000)⟩, ⟨49, true, (514417/1000000)⟩, ⟨38, true, (316139/1000000)⟩, ⟨13, false, (27757332423/50000000000)⟩, ⟨35, false, (205651/250000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 20, 21, 22, 24, 26, 30, 35, 36, 38, 42, 53, 61, 62, 65, 67, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 128, [13, 39, 37, 8, 23, 30, 21], ⟨14, true, (83933/250000)⟩⟩, ⟨.polynomial 125, [18, 21, 0, 30, 16, 2, 23], ⟨79, true, (179823/1000000)⟩⟩, ⟨.polynomial 45, [8, 40, 35], ⟨25, true, (437251/1000000)⟩⟩, ⟨.polynomial 129, [13, 39, 12], ⟨28, true, (58993/200000)⟩⟩, ⟨.polynomial 46, [23, 42, 9], ⟨35, true, (364003/500000)⟩⟩, ⟨.polynomial 47, [44, 17, 35], ⟨13, true, (197433/500000)⟩⟩, ⟨.polynomial 51, [41, 40, 13], ⟨235, true, (12417/31250)⟩⟩, ⟨.polynomial 52, [42, 7, 37], ⟨123, true, (66331/200000)⟩⟩]
def state117 : List Endpoint := [⟨123, true, (66331/200000)⟩, ⟨235, true, (12417/31250)⟩, ⟨13, true, (197433/500000)⟩, ⟨35, true, (364003/500000)⟩, ⟨28, true, (58993/200000)⟩, ⟨25, true, (437251/1000000)⟩, ⟨79, true, (179823/1000000)⟩, ⟨14, true, (83933/250000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 56, [41, 10, 35], ⟨259, true, (350619/1000000)⟩⟩, ⟨.polynomial 60, [13, 37, 12], ⟨145, true, (350447/1000000)⟩⟩, ⟨.polynomial 100, [38, 11, 30], ⟨149, true, (39417/125000)⟩⟩, ⟨.polynomial 124, [1], ⟨134, false, (649553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [38, 19, 26, 51, 6, 23], ⟨16, true, (209923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [38, 43, 0, 52, 11, 42, 33], ⟨679, true, (112561/1000000)⟩⟩]
def state118 : List Endpoint := [⟨679, true, (112561/1000000)⟩, ⟨16, true, (209923/1000000)⟩, ⟨134, false, (649553/1000000)⟩, ⟨149, true, (39417/125000)⟩, ⟨145, true, (350447/1000000)⟩, ⟨259, true, (350619/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-437251/1000000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-316139/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-364003/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-197433/500000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-12417/31250),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-66331/200000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-142403/200000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-350619/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((649553/1000000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-39417/125000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-209923/1000000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-251251/1000000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-104963/1000000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((70337/250000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-112561/1000000),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-49193/125000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,2,6,5) [7] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (-1,[4, 7]), (1,[0, 4]), (1,[6]), ((-449/1000),[])]
def factor34 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-58993/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state118, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (437251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((437251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (316139/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((316139/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (364003/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((364003/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (197433/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((197433/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (12417/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((12417/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (66331/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((66331/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (142403/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((142403/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (350619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((350619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (649553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((649553/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (39417/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((39417/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (209923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((209923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨27, true, (251251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((251251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (104963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((104963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (70337/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((70337/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (112561/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((112561/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (49193/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((49193/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation32.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,6,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (58993/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((58993/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((45959/200000),(245549/1000000)), ((163597/500000),(6601/20000)), ((381443/500000),(382871/500000)), ((68537/125000),(660899/1000000)), ((300763/500000),(660899/1000000)), ((756257/1000000),(761213/1000000)), ((413347/1000000),(259811/500000)), ((120517/500000),(274637/1000000)), ((97857/250000),(961057/2000000)), ((5411/8000),(354989/500000)), ((15316/15625),1), ((154651/500000),(193783/500000)), ((175003/1000000),(226027/1000000)), ((60663/62500),1)]

def box0 : Box := [((67903/500000),(329803/1000000)), ((186721/1000000),(21263/50000)), ((133301/200000),(205651/250000)), ((479727/1000000),(75597/100000)), ((479727/1000000),(205651/250000)), ((24633/40000),(404911/500000)), ((286861/1000000),(22091/40000)), ((157219/1000000),(366931/1000000)), ((328057/1000000),(961057/2000000)), ((154273/250000),(809659/1000000)), ((861277/1000000),1), ((33679/125000),(507963/1000000)), ((68989/500000),(14381/40000)), ((844069/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(67903/500000)⟩, ⟨1,1,true,(186721/1000000)⟩, ⟨2,11,true,(33679/125000)⟩, ⟨3,2,true,(133301/200000)⟩, ⟨4,0,false,(329803/1000000)⟩, ⟨4,5,true,(24633/40000)⟩, ⟨5,12,true,(68989/500000)⟩, ⟨6,1,false,(21263/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((67903/500000),(329803/1000000)), ((186721/1000000),(51633/125000)), ((133301/200000),(404427/500000)), ((68537/125000),(75597/100000)), ((488597/1000000),(205651/250000)), ((24633/40000),(404911/500000)), ((286861/1000000),(22091/40000)), ((157219/1000000),(366931/1000000)), ((328057/1000000),(961057/2000000)), ((154273/250000),(809659/1000000)), ((181677/200000),1), ((33679/125000),(238553/500000)), ((68989/500000),(14381/40000)), ((422521/500000),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(51633/125000)⟩, ⟨8,10,true,(109247/125000)⟩, ⟨8,13,true,(422521/500000)⟩, ⟨9,4,true,(488597/1000000)⟩, ⟨10,2,false,(404427/500000)⟩, ⟨10,3,true,(68537/125000)⟩, ⟨10,10,true,(181677/200000)⟩, ⟨10,11,false,(238553/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((67903/500000),(329803/1000000)), ((193331/1000000),(51633/125000)), ((133301/200000),(404427/500000)), ((68537/125000),(66643/100000)), ((488597/1000000),(205651/250000)), ((24633/40000),(761213/1000000)), ((167829/500000),(259811/500000)), ((157219/1000000),(82587/250000)), ((328057/1000000),(961057/2000000)), ((154273/250000),(48827/62500)), ((181677/200000),1), ((33679/125000),(238553/500000)), ((68989/500000),(14381/40000)), ((453441/500000),1)]
def cutGroup2 : List Cut := [⟨11,3,false,(66643/100000)⟩, ⟨12,5,false,(761213/1000000)⟩, ⟨12,13,true,(453441/500000)⟩, ⟨13,6,true,(167829/500000)⟩, ⟨14,6,false,(259811/500000)⟩, ⟨14,7,false,(82587/250000)⟩, ⟨15,1,true,(193331/1000000)⟩, ⟨16,9,false,(48827/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((67903/500000),(329803/1000000)), ((193331/1000000),(51633/125000)), ((133301/200000),(404427/500000)), ((68537/125000),(66643/100000)), ((488597/1000000),(660899/1000000)), ((24633/40000),(761213/1000000)), ((187887/500000),(259811/500000)), ((157219/1000000),(274637/1000000)), ((97857/250000),(961057/2000000)), ((5411/8000),(48827/62500)), ((181677/200000),1), ((33679/125000),(238553/500000)), ((68989/500000),(353201/1000000)), ((453441/500000),1)]
def cutGroup3 : List Cut := [⟨17,4,false,(164211/200000)⟩, ⟨18,6,true,(169743/500000)⟩, ⟨19,12,false,(353201/1000000)⟩, ⟨20,9,true,(5411/8000)⟩, ⟨21,6,true,(187887/500000)⟩, ⟨21,7,false,(274637/1000000)⟩, ⟨22,4,false,(660899/1000000)⟩, ⟨22,8,true,(97857/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((151091/1000000),(329803/1000000)), ((193331/1000000),(51633/125000)), ((133301/200000),(382871/500000)), ((68537/125000),(660899/1000000)), ((126103/250000),(660899/1000000)), ((24633/40000),(761213/1000000)), ((187887/500000),(259811/500000)), ((163539/1000000),(274637/1000000)), ((97857/250000),(961057/2000000)), ((5411/8000),(48827/62500)), ((181677/200000),1), ((33679/125000),(193783/500000)), ((38107/250000),(13263/40000)), ((453441/500000),1)]
def cutGroup4 : List Cut := [⟨23,7,true,(163539/1000000)⟩, ⟨24,12,false,(13263/40000)⟩, ⟨25,4,true,(126103/250000)⟩, ⟨26,0,true,(151091/1000000)⟩, ⟨27,2,false,(382871/500000)⟩, ⟨27,11,false,(193783/500000)⟩, ⟨28,12,true,(38107/250000)⟩, ⟨29,3,false,(660899/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((45959/200000),(329803/1000000)), ((25927/100000),(51633/125000)), ((133301/200000),(382871/500000)), ((68537/125000),(660899/1000000)), ((68537/125000),(660899/1000000)), ((312253/500000),(761213/1000000)), ((413347/1000000),(259811/500000)), ((120517/500000),(274637/1000000)), ((97857/250000),(961057/2000000)), ((5411/8000),(354989/500000)), ((181677/200000),1), ((33679/125000),(193783/500000)), ((38107/250000),(13263/40000)), ((453441/500000),1)]
def cutGroup5 : List Cut := [⟨29,4,true,(68537/125000)⟩, ⟨30,5,true,(312253/500000)⟩, ⟨31,0,true,(188707/1000000)⟩, ⟨32,1,true,(25927/100000)⟩, ⟨32,7,true,(120517/500000)⟩, ⟨32,9,false,(354989/500000)⟩, ⟨33,6,true,(413347/1000000)⟩, ⟨34,0,true,(45959/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((45959/200000),(245549/1000000)), ((163597/500000),(184199/500000)), ((748027/1000000),(382871/500000)), ((68537/125000),(660899/1000000)), ((300763/500000),(660899/1000000)), ((745459/1000000),(761213/1000000)), ((413347/1000000),(259811/500000)), ((120517/500000),(274637/1000000)), ((97857/250000),(961057/2000000)), ((5411/8000),(354989/500000)), ((181677/200000),1), ((154651/500000),(193783/500000)), ((175003/1000000),(13263/40000)), ((453441/500000),1)]
def cutGroup6 : List Cut := [⟨1,1,true,(163597/500000)⟩, ⟨2,11,true,(154651/500000)⟩, ⟨3,2,true,(748027/1000000)⟩, ⟨3,4,true,(300763/500000)⟩, ⟨4,0,false,(245549/1000000)⟩, ⟨4,5,true,(745459/1000000)⟩, ⟨5,12,true,(175003/1000000)⟩, ⟨6,1,false,(184199/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨7,1,false,(6601/20000)⟩, ⟨7,2,true,(381443/500000)⟩, ⟨7,5,true,(756257/1000000)⟩, ⟨8,10,true,(15316/15625)⟩, ⟨8,12,false,(226027/1000000)⟩, ⟨8,13,true,(60663/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state118, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state118, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor10.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor10 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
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
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  exact coordinate_false p hbox hs hstate118


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(961057/2000000),true⟩)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmmmpppmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpppmpmpl
