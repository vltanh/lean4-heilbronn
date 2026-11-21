module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRmmppm

/-! The scalar contradiction of the BC/SH route Rmmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmpmp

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-766311227/6250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((5590251751/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((844820595219/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1477508683/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-226595816547/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-8316759439/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((5591960033/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2581787973/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((5233036777/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-10816020303/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1197466203/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-50554930401/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb20 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 6, .central true, .hull 2, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 5, .central true, .hull 2, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb21 := (Bracket.fact (2,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨125, true, (69416594339/200000000000)⟩, ⟨249, true, (3575745684747/11000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨58, true, (133246081621/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨34, true, (286109183719/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (10469386617/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((10469386617/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (28831097751/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((28831097751/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (278724070921/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((278724070921/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (29192626627/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((29192626627/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (426847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((426847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (29192825721/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((29192825721/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6233554662419/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6233554662419/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (10734620733/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((10734620733/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (364421/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((364421/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (317921244821/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((317921244821/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5894818313/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5894818313/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (186209/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((186209/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (79482753023/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((79482753023/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (186209/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((186209/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (900038281479/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((900038281479/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (274109062239/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((274109062239/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (79482753023/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((79482753023/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (426847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((426847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (359091738857/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((359091738857/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (510396894927/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((510396894927/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (611112775801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((611112775801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (33307065099/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-33307065099/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (7194285551/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-7194285551/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (221275929079/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-221275929079/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (73153/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-73153/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (69416594339/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-69416594339/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (3575745684747/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-3575745684747/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (484131663047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-484131663047/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (133246081621/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-133246081621/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (140908261143/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-140908261143/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (3330748211/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3330748211/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (286109183719/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-286109183719/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (35381209267/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-35381209267/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [[(-1,[45, 579]), (-1,[57, 459]), (1,[59, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,4,7,9⟩
def clause : Clause := [[(-1,[14, 179]), (1,[17, 149]), (-1,[19, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(-1,[249, 579]), (1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 1 6 9
def clause : Clause := [[(1,[126, 39]), (-1,[169, 23]), (-1,[269, 13]), (-1,[129, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 5 0 1 7 9
def clause : Clause := [[(-1,[17, 459]), (-1,[179, 45]), (-1,[79, 145]), (1,[19, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 1 0 4 7 9
def clause : Clause := [[(-1,[47, 159]), (1,[479, 15]), (-1,[79, 145]), (-1,[49, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 8 0 1 7 9
def clause : Clause := [[(-1,[17, 589]), (-1,[179, 58]), (-1,[79, 158]), (1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(1,[15, 789]), (-1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (1,0,2,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(-1,[27, 179]), (1,[17, 279]), (-1,[79, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [[(-1,[13, 269]), (-1,[139, 26]), (-1,[19, 236]), (1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(1,[57, 149]), (-1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨9,0,2,1,7⟩
def clause : Clause := [[(-1,[29, 179]), (1,[19, 279]), (-1,[79, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,0,4,5,7⟩
def clause : Clause := [[(-1,[49, 579]), (1,[59, 479]), (-1,[79, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def terms : SignedPoly := earSupportTerms (3,1,5,4,8) false (609961/250000)
def clause : Clause := [(terms.index facts).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(-1,[39, 579]), (1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 0 4 1 8
def clause : Clause := [[(-1,[14, 368]), (-1,[148, 36]), (1,[18, 346]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    signed_clause hs C70.terms (by
      have h := p.upper_area.2
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 1 5 4 8 false (73/100) (66/125) (38/125) (609961/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,1,5) false (73/100) (33307065099/62500000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,1,5) false (33307065099/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 1 5 true
              [(-1,[2]), (-1,[4, 5]), (1,[2, 5])] ((-33307065099/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 54, 24], ⟨17, false, (48543/200000)⟩⟩, ⟨.polynomial 1, [3, 34, 32], ⟨457, false, (371449/1000000)⟩⟩, ⟨.polynomial 2, [3, 35, 26], ⟨479, false, (169101/500000)⟩⟩, ⟨.polynomial 3, [70, 44, 66, 46, 23], ⟨358, true, (62923/500000)⟩⟩, ⟨.polynomial 4, [72, 42, 69, 46, 22], ⟨346, true, (26643/250000)⟩⟩, ⟨.polynomial 5, [68, 45, 67, 46, 25], ⟨389, true, (125563/1000000)⟩⟩, ⟨.polynomial 6, [72, 2, 69, 45, 25], ⟨138, true, (53823/250000)⟩⟩, ⟨.polynomial 7, [49, 42, 48, 43, 14], ⟨148, true, (71833/500000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (71833/500000)⟩, ⟨138, true, (53823/250000)⟩, ⟨389, true, (125563/1000000)⟩, ⟨346, true, (26643/250000)⟩, ⟨358, true, (62923/500000)⟩, ⟨479, false, (169101/500000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨17, false, (48543/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 36, 66, 42, 6], ⟨59, true, (93843/1000000)⟩⟩, ⟨.polynomial 9, [52, 38, 48, 43, 11], ⟨359, true, (22663/200000)⟩⟩, ⟨.polynomial 10, [76, 42, 66, 52, 13], ⟨14, true, (291757/1000000)⟩⟩, ⟨.polynomial 11, [77, 34, 67, 4, 14], ⟨18, true, (39973/200000)⟩⟩, ⟨.polynomial 12, [1, 36, 68, 45, 13], ⟨17, true, (101259/1000000)⟩⟩, ⟨.polynomial 13, [64, 44, 61, 46, 15], ⟨127, true, (8667/62500)⟩⟩, ⟨.polynomial 14, [56, 45, 53, 47, 16], ⟨137, true, (81369/500000)⟩⟩, ⟨.polynomial 15, [64, 43, 59, 49, 12], ⟨259, true, (114961/1000000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (114961/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨17, true, (101259/1000000)⟩, ⟨18, true, (39973/200000)⟩, ⟨14, true, (291757/1000000)⟩, ⟨359, true, (22663/200000)⟩, ⟨59, true, (93843/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [42, 90, 61, 82, 63, 81, 32], ⟨126, true, (47567/500000)⟩⟩, ⟨.polynomial 17, [59, 71, 49, 81, 57, 4, 20], ⟨47, true, (103123/500000)⟩⟩, ⟨.polynomial 18, [7, 8, 50, 85, 74, 61, 24], ⟨49, true, (260707/1000000)⟩⟩, ⟨.polynomial 19, [47, 85, 73, 58, 10, 4, 22], ⟨57, true, (32891/250000)⟩⟩, ⟨.polynomial 20, [70, 57, 65, 62, 69, 58, 31], ⟨469, true, (153081/1000000)⟩⟩, ⟨.polynomial 21, [53, 86, 77, 16, 2, 59, 36], ⟨369, true, (107307/1000000)⟩⟩, ⟨.polynomial 22, [9, 56, 46, 83, 76, 58, 34], ⟨457, true, (71811/500000)⟩⟩, ⟨.polynomial 23, [51, 74, 67, 59, 7, 56, 24], ⟨257, true, (19473/125000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (19473/125000)⟩, ⟨457, true, (71811/500000)⟩, ⟨369, true, (107307/1000000)⟩, ⟨469, true, (153081/1000000)⟩, ⟨57, true, (32891/250000)⟩, ⟨49, true, (260707/1000000)⟩, ⟨47, true, (103123/500000)⟩, ⟨126, true, (47567/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 56, 83, 64, 90, 58, 30], ⟨49, true, (139899/500000)⟩⟩, ⟨.polynomial 25, [7, 54, 79, 61, 0, 56, 39], ⟨479, true, (111893/1000000)⟩⟩, ⟨.polynomial 26, [13, 53, 50, 83, 80, 56, 38], ⟨578, true, (70149/500000)⟩⟩, ⟨.polynomial 27, [100, 53, 16, 72, 98, 6, 36], ⟨69, true, (27763/200000)⟩⟩, ⟨.polynomial 28, [101, 52, 79, 82, 99, 2, 43], ⟨279, true, (21851/200000)⟩⟩, ⟨.polynomial 29, [96, 53, 68, 83, 95, 57, 43], ⟨379, true, (49173/250000)⟩⟩, ⟨.polynomial 30, [60, 84, 18, 58, 87, 54, 44], ⟨789, true, (54507/500000)⟩⟩, ⟨.polynomial 31, [74, 55, 67, 1, 73, 59, 37], ⟨479, true, (128431/1000000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (128431/1000000)⟩, ⟨789, true, (54507/500000)⟩, ⟨379, true, (49173/250000)⟩, ⟨279, true, (21851/200000)⟩, ⟨69, true, (27763/200000)⟩, ⟨578, true, (70149/500000)⟩, ⟨479, true, (111893/1000000)⟩, ⟨49, true, (139899/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [99, 55, 91, 26, 98, 59, 38], ⟨89, true, (49119/200000)⟩⟩, ⟨.polynomial 33, [98, 93, 28], ⟨34, true, (73143/250000)⟩⟩, ⟨.polynomial 34, [99, 6, 12], ⟨39, true, (169561/500000)⟩⟩, ⟨.polynomial 35, [15, 22, 66], ⟨15, true, (325823/1000000)⟩⟩, ⟨.polynomial 36, [23, 90, 60], ⟨19, true, (287259/1000000)⟩⟩, ⟨.polynomial 37, [87, 82, 16], ⟨249, true, (339081/1000000)⟩⟩, ⟨.polynomial 38, [14, 24, 69], ⟨125, true, (6054/15625)⟩⟩, ⟨.polynomial 39, [25, 10, 63], ⟨129, true, (340927/1000000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (340927/1000000)⟩, ⟨125, true, (6054/15625)⟩, ⟨249, true, (339081/1000000)⟩, ⟨19, true, (287259/1000000)⟩, ⟨15, true, (325823/1000000)⟩, ⟨39, true, (169561/500000)⟩, ⟨34, true, (73143/250000)⟩, ⟨89, true, (49119/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨129, true, (340927/1000000)⟩, ⟨125, true, (6054/15625)⟩, ⟨249, true, (339081/1000000)⟩, ⟨19, true, (287259/1000000)⟩, ⟨15, true, (325823/1000000)⟩, ⟨39, true, (169561/500000)⟩, ⟨34, true, (73143/250000)⟩, ⟨89, true, (49119/200000)⟩, ⟨479, true, (128431/1000000)⟩, ⟨789, true, (54507/500000)⟩, ⟨379, true, (49173/250000)⟩, ⟨578, true, (70149/500000)⟩, ⟨49, true, (139899/500000)⟩, ⟨457, true, (71811/500000)⟩, ⟨57, true, (32891/250000)⟩, ⟨126, true, (47567/500000)⟩, ⟨259, true, (114961/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨17, true, (101259/1000000)⟩, ⟨14, true, (291757/1000000)⟩, ⟨359, true, (22663/200000)⟩, ⟨148, true, (71833/500000)⟩, ⟨17, false, (48543/200000)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (133246081621/500000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 17, 20, 23, 24, 25, 27, 29, 30, 32, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 71, 73, 74, 75, 78, 79, 80, 81, 82, 83, 85, 86, 90, 91, 92, 93, 94, 95, 97, 100, 101, 103, 105, 107, 109, 110, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [17, 10, 46], ⟨139, true, (45243/100000)⟩⟩, ⟨.polynomial 41, [14, 53, 52], ⟨145, true, (164811/500000)⟩⟩, ⟨.polynomial 42, [54, 10, 48], ⟨149, true, (314431/1000000)⟩⟩, ⟨.polynomial 43, [54, 14, 50], ⟨158, true, (163149/500000)⟩⟩, ⟨.polynomial 44, [51, 50, 13], ⟨189, true, (147507/500000)⟩⟩, ⟨.polynomial 45, [8, 28], ⟨16, true, (35067/250000)⟩⟩, ⟨.polynomial 46, [10], ⟨13, true, (325823/1000000)⟩⟩, ⟨.polynomial 47, [5], ⟨134, false, (335189/500000)⟩⟩]
def state5 : List Endpoint := [⟨134, false, (335189/500000)⟩, ⟨13, true, (325823/1000000)⟩, ⟨16, true, (35067/250000)⟩, ⟨189, true, (147507/500000)⟩, ⟨158, true, (163149/500000)⟩, ⟨149, true, (314431/1000000)⟩, ⟨145, true, (164811/500000)⟩, ⟨139, true, (45243/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [], ⟨348, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [54, 72, 79, 85, 81, 74, 67], ⟨368, true, (24261/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [54, 72, 78, 86, 29, 74, 31], ⟨146, true, (116343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [52, 66, 5, 84, 17, 70], ⟨346, true, (107517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [53, 67, 6, 85, 17, 11], ⟨369, true, (11577/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [48, 59, 80, 31, 91, 14, 29], ⟨257, true, (18751/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [49, 60, 81, 32, 20, 73, 71], ⟨347, true, (72451/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [50, 61, 82, 33, 89, 71, 35], ⟨357, true, (295361/1000000)⟩⟩]
def state6 : List Endpoint := [⟨357, true, (295361/1000000)⟩, ⟨347, true, (72451/250000)⟩, ⟨257, true, (18751/100000)⟩, ⟨369, true, (11577/100000)⟩, ⟨346, true, (107517/1000000)⟩, ⟨146, true, (116343/500000)⟩, ⟨368, true, (24261/200000)⟩, ⟨348, false, (249/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [51, 62, 83, 34, 9, 42], ⟨137, false, (7999/25000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [52, 63, 84, 35, 88, 15, 70], ⟨457, true, (185289/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [53, 64, 85, 36, 30, 15], ⟨479, true, (16113/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [54, 65, 86, 37, 88, 15, 67], ⟨578, true, (45311/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [55, 66, 87, 38, 27, 15], ⟨789, true, (117273/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 76, 36, 87, 23, 78, 18], ⟨469, true, (258457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 9, 83, 88, 99, 15, 25], ⟨16, true, (29499/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [55, 12, 38, 86, 54, 47], ⟨169, false, (125153/250000)⟩⟩]
def state7 : List Endpoint := [⟨169, false, (125153/250000)⟩, ⟨16, true, (29499/200000)⟩, ⟨469, true, (258457/1000000)⟩, ⟨789, true, (117273/1000000)⟩, ⟨578, true, (45311/250000)⟩, ⟨479, true, (16113/125000)⟩, ⟨457, true, (185289/1000000)⟩, ⟨137, false, (7999/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [50, 70, 34, 41, 17, 27], ⟨17, true, (22333/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 76, 77, 7, 104, 103, 102], ⟨27, true, (34507/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 77, 78, 8, 32, 100, 19], ⟨37, true, (343721/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [52, 78, 79, 9, 87, 56], ⟨357, false, (13611/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [53, 79, 80, 10, 85, 48, 54], ⟨379, false, (402461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [54, 80, 81, 11, 82, 53], ⟨479, false, (16689/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [54, 76, 11, 82, 94, 30], ⟨127, true, (1171/8000)⟩⟩, ⟨.polynomial 49, [104, 101, 19], ⟨34, true, (293517/1000000)⟩⟩]
def state8 : List Endpoint := [⟨34, true, (293517/1000000)⟩, ⟨127, true, (1171/8000)⟩, ⟨479, false, (16689/50000)⟩, ⟨379, false, (402461/1000000)⟩, ⟨357, false, (13611/25000)⟩, ⟨37, true, (343721/1000000)⟩, ⟨27, true, (34507/250000)⟩, ⟨17, true, (22333/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨34, true, (293517/1000000)⟩, ⟨127, true, (1171/8000)⟩, ⟨479, false, (16689/50000)⟩, ⟨379, false, (402461/1000000)⟩, ⟨357, false, (13611/25000)⟩, ⟨37, true, (343721/1000000)⟩, ⟨27, true, (34507/250000)⟩, ⟨17, true, (22333/200000)⟩, ⟨169, false, (125153/250000)⟩, ⟨16, true, (29499/200000)⟩, ⟨469, true, (258457/1000000)⟩, ⟨789, true, (117273/1000000)⟩, ⟨578, true, (45311/250000)⟩, ⟨479, true, (16113/125000)⟩, ⟨457, true, (185289/1000000)⟩, ⟨137, false, (7999/25000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨347, true, (72451/250000)⟩, ⟨257, true, (18751/100000)⟩, ⟨368, true, (24261/200000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (335189/500000)⟩, ⟨139, true, (45243/100000)⟩, ⟨379, true, (49173/250000)⟩, ⟨57, true, (32891/250000)⟩, ⟨137, true, (81369/500000)⟩, ⟨359, true, (22663/200000)⟩, ⟨17, false, (48543/200000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 31, 42, 46, 49, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 105, 106, 107, 108, 109, 110, 111, 112] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [71, 9, 58], ⟨13, true, (66699/200000)⟩⟩, ⟨.polynomial 51, [72, 71, 20], ⟨38, true, (61461/200000)⟩⟩, ⟨.polynomial 0, [9, 71, 51], ⟨19, true, (59533/200000)⟩⟩, ⟨.polynomial 52, [68, 66, 13], ⟨249, true, (444457/1000000)⟩⟩, ⟨.polynomial 53, [22, 5, 58], ⟨125, true, (85377/200000)⟩⟩, ⟨.polynomial 54, [21, 30, 59], ⟨135, true, (551099/1000000)⟩⟩, ⟨.polynomial 1, [20, 61, 60], ⟨145, true, (371289/1000000)⟩⟩, ⟨.polynomial 2, [62, 20, 56], ⟨149, true, (39363/125000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (39363/125000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨135, true, (551099/1000000)⟩, ⟨125, true, (85377/200000)⟩, ⟨249, true, (444457/1000000)⟩, ⟨19, true, (59533/200000)⟩, ⟨38, true, (61461/200000)⟩, ⟨13, true, (66699/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [62, 20, 58], ⟨158, true, (91811/250000)⟩⟩, ⟨.polynomial 56, [59, 58, 20], ⟨189, true, (303273/1000000)⟩⟩, ⟨.polynomial 3, [82, 70, 8, 72, 56], ⟨358, true, (32903/250000)⟩⟩, ⟨.polynomial 4, [11, 69, 82, 72, 55], ⟨346, true, (13457/125000)⟩⟩, ⟨.polynomial 6, [11, 1, 10, 6, 57], ⟨138, true, (249793/1000000)⟩⟩, ⟨.polynomial 7, [74, 70, 73, 6, 47], ⟨148, true, (162041/1000000)⟩⟩, ⟨.polynomial 57, [86, 66, 38, 40, 18], ⟨59, true, (59207/500000)⟩⟩, ⟨.polynomial 10, [14, 7, 12, 76, 45], ⟨14, true, (343117/1000000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (343117/1000000)⟩, ⟨59, true, (59207/500000)⟩, ⟨148, true, (162041/1000000)⟩, ⟨138, true, (249793/1000000)⟩, ⟨346, true, (13457/125000)⟩, ⟨358, true, (32903/250000)⟩, ⟨189, true, (303273/1000000)⟩, ⟨158, true, (91811/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [15, 6, 13, 3, 46], ⟨18, true, (12717/50000)⟩⟩, ⟨.polynomial 13, [83, 71, 12, 72, 46], ⟨127, true, (75993/500000)⟩⟩, ⟨.polynomial 14, [79, 72, 12, 73, 47], ⟨137, true, (41443/250000)⟩⟩, ⟨.polynomial 58, [25, 68, 88, 1, 46], ⟨279, true, (111123/1000000)⟩⟩, ⟨.polynomial 59, [25, 69, 89, 1, 23], ⟨17, true, (29433/250000)⟩⟩, ⟨.polynomial 15, [17, 73, 1, 77, 23], ⟨259, true, (154799/1000000)⟩⟩, ⟨.polynomial 60, [81, 75, 44, 78, 50], ⟨359, true, (12111/100000)⟩⟩, ⟨.polynomial 61, [84, 93, 9, 94, 83, 32, 54], ⟨46, true, (12671/125000)⟩⟩]
def state11 : List Endpoint := [⟨46, true, (12671/125000)⟩, ⟨359, true, (12111/100000)⟩, ⟨259, true, (154799/1000000)⟩, ⟨17, true, (29433/250000)⟩, ⟨279, true, (111123/1000000)⟩, ⟨137, true, (41443/250000)⟩, ⟨127, true, (75993/500000)⟩, ⟨18, true, (12717/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [23, 87, 46, 98, 21, 92, 66], ⟨126, true, (61581/500000)⟩⟩, ⟨.polynomial 63, [97, 11, 14, 9, 23, 18, 46], ⟨58, true, (183189/500000)⟩⟩, ⟨.polynomial 64, [78, 10, 95, 19, 11, 81, 54], ⟨57, true, (18469/125000)⟩⟩, ⟨.polynomial 23, [79, 93, 7, 20, 5, 82, 55], ⟨257, true, (96031/500000)⟩⟩, ⟨.polynomial 65, [45, 81, 51, 21, 87, 82, 61], ⟨479, true, (28439/200000)⟩⟩, ⟨.polynomial 26, [8, 80, 78, 3, 98, 20, 67], ⟨578, true, (92341/500000)⟩⟩, ⟨.polynomial 66, [30, 84, 92, 9, 102, 85, 45], ⟨45, true, (294047/1000000)⟩⟩, ⟨.polynomial 28, [108, 80, 97, 100, 106, 2, 72], ⟨279, true, (56519/500000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (56519/500000)⟩, ⟨45, true, (294047/1000000)⟩, ⟨578, true, (92341/500000)⟩, ⟨479, true, (28439/200000)⟩, ⟨257, true, (96031/500000)⟩, ⟨57, true, (18469/125000)⟩, ⟨58, true, (183189/500000)⟩, ⟨126, true, (61581/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨279, true, (56519/500000)⟩, ⟨45, true, (294047/1000000)⟩, ⟨578, true, (92341/500000)⟩, ⟨257, true, (96031/500000)⟩, ⟨57, true, (18469/125000)⟩, ⟨58, true, (183189/500000)⟩, ⟨126, true, (61581/500000)⟩, ⟨46, true, (12671/125000)⟩, ⟨359, true, (12111/100000)⟩, ⟨259, true, (154799/1000000)⟩, ⟨17, true, (29433/250000)⟩, ⟨137, true, (41443/250000)⟩, ⟨127, true, (75993/500000)⟩, ⟨18, true, (12717/50000)⟩, ⟨14, true, (343117/1000000)⟩, ⟨148, true, (162041/1000000)⟩, ⟨346, true, (13457/125000)⟩, ⟨158, true, (91811/250000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨135, true, (551099/1000000)⟩, ⟨249, true, (444457/1000000)⟩, ⟨38, true, (61461/200000)⟩, ⟨13, true, (66699/200000)⟩, ⟨479, false, (16689/50000)⟩, ⟨169, false, (125153/250000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 23, 25, 26, 28, 30, 31, 34, 40, 48, 52, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [70, 47, 19, 67, 22, 50, 38], ⟨379, true, (103661/500000)⟩⟩, ⟨.polynomial 30, [18, 68, 14, 51, 6, 48, 39], ⟨789, true, (144497/1000000)⟩⟩, ⟨.polynomial 31, [62, 49, 20, 1, 61, 52, 34], ⟨479, true, (154317/1000000)⟩⟩, ⟨.polynomial 67, [75, 10, 66], ⟨24, true, (35921/125000)⟩⟩, ⟨.polynomial 33, [73, 11, 20], ⟨34, true, (37753/125000)⟩⟩, ⟨.polynomial 35, [9, 15, 57], ⟨15, true, (89621/250000)⟩⟩, ⟨.polynomial 36, [16, 73, 53], ⟨19, true, (75933/250000)⟩⟩, ⟨.polynomial 68, [73, 13, 63], ⟨123, true, (154581/500000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (154581/500000)⟩, ⟨19, true, (75933/250000)⟩, ⟨15, true, (89621/250000)⟩, ⟨34, true, (37753/125000)⟩, ⟨24, true, (35921/125000)⟩, ⟨479, true, (154317/1000000)⟩, ⟨789, true, (144497/1000000)⟩, ⟨379, true, (103661/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [11, 20, 60], ⟨125, true, (54631/125000)⟩⟩, ⟨.polynomial 69, [34, 20, 61], ⟨135, true, (554133/1000000)⟩⟩, ⟨.polynomial 40, [21, 9, 57], ⟨139, true, (233047/500000)⟩⟩, ⟨.polynomial 42, [64, 8, 58], ⟨149, true, (340317/1000000)⟩⟩, ⟨.polynomial 43, [64, 14, 60], ⟨158, true, (185341/500000)⟩⟩, ⟨.polynomial 44, [61, 60, 11], ⟨189, true, (330497/1000000)⟩⟩, ⟨.polynomial 45, [7, 38], ⟨16, true, (77549/500000)⟩⟩, ⟨.polynomial 46, [9], ⟨13, true, (89621/250000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (89621/250000)⟩, ⟨16, true, (77549/500000)⟩, ⟨189, true, (330497/1000000)⟩, ⟨158, true, (185341/500000)⟩, ⟨149, true, (340317/1000000)⟩, ⟨139, true, (233047/500000)⟩, ⟨135, true, (554133/1000000)⟩, ⟨125, true, (54631/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 47, [34], ⟨134, false, (628711/1000000)⟩⟩, ⟨.polynomial 70, [7], ⟨345, false, (445867/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 81, 25, 90, 39, 83, 76], ⟨368, true, (125613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 81, 87, 91, 33, 83, 34], ⟨146, true, (253723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [62, 76, 5, 89, 15, 79], ⟨346, true, (1089/10000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [62, 2, 89, 90, 14, 10, 7], ⟨169, true, (67163/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [58, 69, 89, 32, 96, 13, 31], ⟨257, true, (110411/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [59, 70, 90, 33, 93, 13, 31], ⟨357, true, (304377/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (304377/1000000)⟩, ⟨257, true, (110411/500000)⟩, ⟨169, true, (67163/200000)⟩, ⟨346, true, (1089/10000)⟩, ⟨146, true, (253723/1000000)⟩, ⟨368, true, (125613/1000000)⟩, ⟨345, false, (445867/1000000)⟩, ⟨134, false, (628711/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [60, 71, 91, 34, 8, 53], ⟨137, false, (2503/8000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [61, 72, 92, 35, 26, 43, 79], ⟨457, true, (196981/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [62, 73, 93, 36, 31, 13, 75], ⟨578, true, (10627/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [62, 83, 33, 93, 47, 84, 15], ⟨469, true, (55531/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [62, 8, 34, 91, 61, 55], ⟨169, false, (19969/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [58, 76, 28, 40, 13, 22], ⟨17, true, (15161/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [58, 82, 83, 4, 94, 21], ⟨127, true, (153681/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [59, 83, 84, 5, 90, 21], ⟨137, true, (83139/500000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (83139/500000)⟩, ⟨127, true, (153681/1000000)⟩, ⟨17, true, (15161/125000)⟩, ⟨169, false, (19969/40000)⟩, ⟨469, true, (55531/200000)⟩, ⟨578, true, (10627/50000)⟩, ⟨457, true, (196981/1000000)⟩, ⟨137, false, (2503/8000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [101, 39, 11], ⟨34, true, (75817/250000)⟩⟩, ⟨.polynomial 51, [102, 101, 14], ⟨38, true, (311613/1000000)⟩⟩, ⟨.polynomial 71, [38, 4, 86], ⟨15, true, (9051/25000)⟩⟩, ⟨.polynomial 0, [5, 102, 82], ⟨19, true, (38411/125000)⟩⟩, ⟨.polynomial 52, [99, 97, 8], ⟨249, true, (92731/200000)⟩⟩, ⟨.polynomial 53, [14, 6, 89], ⟨125, true, (467503/1000000)⟩⟩, ⟨.polynomial 72, [7, 38, 85], ⟨129, true, (359719/1000000)⟩⟩, ⟨.polynomial 54, [15, 7, 91], ⟨135, true, (112731/200000)⟩⟩]
def state17 : List Endpoint := [⟨135, true, (112731/200000)⟩, ⟨129, true, (359719/1000000)⟩, ⟨125, true, (467503/1000000)⟩, ⟨249, true, (92731/200000)⟩, ⟨19, true, (38411/125000)⟩, ⟨15, true, (9051/25000)⟩, ⟨38, true, (311613/1000000)⟩, ⟨34, true, (75817/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨135, true, (112731/200000)⟩, ⟨129, true, (359719/1000000)⟩, ⟨125, true, (467503/1000000)⟩, ⟨249, true, (92731/200000)⟩, ⟨19, true, (38411/125000)⟩, ⟨15, true, (9051/25000)⟩, ⟨38, true, (311613/1000000)⟩, ⟨34, true, (75817/250000)⟩, ⟨137, true, (83139/500000)⟩, ⟨169, false, (19969/40000)⟩, ⟨578, true, (10627/50000)⟩, ⟨457, true, (196981/1000000)⟩, ⟨137, false, (2503/8000)⟩, ⟨357, true, (304377/1000000)⟩, ⟨257, true, (110411/500000)⟩, ⟨169, true, (67163/200000)⟩, ⟨345, false, (445867/1000000)⟩, ⟨134, false, (628711/1000000)⟩, ⟨13, true, (89621/250000)⟩, ⟨16, true, (77549/500000)⟩, ⟨189, true, (330497/1000000)⟩, ⟨149, true, (340317/1000000)⟩, ⟨123, true, (154581/500000)⟩, ⟨24, true, (35921/125000)⟩, ⟨479, true, (154317/1000000)⟩, ⟨379, true, (103661/500000)⟩, ⟨58, true, (183189/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 28, 32, 36, 37, 39, 45, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 73, [8, 25, 49], ⟨139, true, (2333/5000)⟩⟩, ⟨.polynomial 1, [12, 56, 55], ⟨145, true, (382981/1000000)⟩⟩, ⟨.polynomial 55, [56, 12, 52], ⟨158, true, (19927/50000)⟩⟩, ⟨.polynomial 74, [78, 29, 76, 8, 42], ⟨25, true, (90679/500000)⟩⟩, ⟨.polynomial 75, [27, 5, 79, 7, 40], ⟨29, true, (170583/1000000)⟩⟩, ⟨.polynomial 3, [77, 65, 11, 67, 51], ⟨358, true, (13249/100000)⟩⟩, ⟨.polynomial 4, [13, 64, 77, 67, 50], ⟨346, true, (54541/500000)⟩⟩, ⟨.polynomial 6, [25, 1, 13, 7, 52], ⟨138, true, (261379/1000000)⟩⟩]
def state18 : List Endpoint := [⟨138, true, (261379/1000000)⟩, ⟨346, true, (54541/500000)⟩, ⟨358, true, (13249/100000)⟩, ⟨29, true, (170583/1000000)⟩, ⟨25, true, (90679/500000)⟩, ⟨158, true, (19927/50000)⟩, ⟨145, true, (382981/1000000)⟩, ⟨139, true, (2333/5000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 76, [30, 68, 75, 69, 40], ⟨234, true, (101317/1000000)⟩⟩, ⟨.polynomial 77, [71, 1, 69, 9, 26], ⟨358, true, (144201/1000000)⟩⟩, ⟨.polynomial 7, [71, 67, 70, 8, 26], ⟨148, true, (172191/1000000)⟩⟩, ⟨.polynomial 10, [29, 32, 15, 72, 42], ⟨14, true, (373897/1000000)⟩⟩, ⟨.polynomial 11, [30, 32, 16, 4, 43], ⟨18, true, (28811/100000)⟩⟩, ⟨.polynomial 78, [1, 67, 18, 68, 43], ⟨17, true, (122777/1000000)⟩⟩, ⟨.polynomial 13, [80, 68, 16, 69, 44], ⟨127, true, (79381/500000)⟩⟩, ⟨.polynomial 14, [76, 69, 15, 70, 45], ⟨137, true, (167867/1000000)⟩⟩]
def state19 : List Endpoint := [⟨137, true, (167867/1000000)⟩, ⟨127, true, (79381/500000)⟩, ⟨17, true, (122777/1000000)⟩, ⟨18, true, (28811/100000)⟩, ⟨14, true, (373897/1000000)⟩, ⟨148, true, (172191/1000000)⟩, ⟨358, true, (144201/1000000)⟩, ⟨234, true, (101317/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 79, [71, 13, 5, 70, 46], ⟨178, true, (5951/62500)⟩⟩, ⟨.polynomial 80, [12, 38, 21, 20, 52], ⟨49, true, (17693/50000)⟩⟩, ⟨.polynomial 81, [13, 67, 87, 19, 56], ⟨279, true, (115037/1000000)⟩⟩, ⟨.polynomial 82, [1, 71, 88, 75, 46], ⟨59, true, (124507/1000000)⟩⟩, ⟨.polynomial 15, [23, 72, 1, 76, 47], ⟨259, true, (161239/1000000)⟩⟩, ⟨.polynomial 60, [80, 74, 20, 77, 50], ⟨359, true, (15453/125000)⟩⟩, ⟨.polynomial 61, [83, 92, 11, 93, 82, 41, 54], ⟨46, true, (103761/1000000)⟩⟩, ⟨.polynomial 83, [81, 26, 38, 14, 22, 88, 59], ⟨369, true, (3509/25000)⟩⟩]
def state20 : List Endpoint := [⟨369, true, (3509/25000)⟩, ⟨46, true, (103761/1000000)⟩, ⟨359, true, (15453/125000)⟩, ⟨259, true, (161239/1000000)⟩, ⟨59, true, (124507/1000000)⟩, ⟨279, true, (115037/1000000)⟩, ⟨49, true, (17693/50000)⟩, ⟨178, true, (5951/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [42, 87, 23, 98, 28, 92, 66], ⟨126, true, (128707/1000000)⟩⟩, ⟨.polynomial 63, [97, 14, 15, 13, 31, 23, 42], ⟨58, true, (105383/250000)⟩⟩, ⟨.polynomial 64, [78, 14, 95, 24, 6, 81, 55], ⟨57, true, (9773/62500)⟩⟩, ⟨.polynomial 66, [34, 81, 89, 13, 99, 82, 39], ⟨45, true, (305963/1000000)⟩⟩, ⟨.polynomial 28, [51, 77, 94, 97, 103, 52, 69], ⟨279, true, (115597/1000000)⟩⟩, ⟨.polynomial 29, [101, 78, 29, 98, 47, 81, 69], ⟨379, true, (106407/500000)⟩⟩, ⟨.polynomial 30, [27, 99, 17, 82, 4, 79, 70], ⟨789, true, (1013/6250)⟩⟩, ⟨.polynomial 31, [93, 80, 29, 1, 92, 83, 65], ⟨479, true, (159621/1000000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (159621/1000000)⟩, ⟨789, true, (1013/6250)⟩, ⟨379, true, (106407/500000)⟩, ⟨279, true, (115597/1000000)⟩, ⟨45, true, (305963/1000000)⟩, ⟨57, true, (9773/62500)⟩, ⟨58, true, (105383/250000)⟩, ⟨126, true, (128707/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨479, true, (159621/1000000)⟩, ⟨789, true, (1013/6250)⟩, ⟨379, true, (106407/500000)⟩, ⟨279, true, (115597/1000000)⟩, ⟨45, true, (305963/1000000)⟩, ⟨57, true, (9773/62500)⟩, ⟨58, true, (105383/250000)⟩, ⟨126, true, (128707/1000000)⟩, ⟨369, true, (3509/25000)⟩, ⟨46, true, (103761/1000000)⟩, ⟨359, true, (15453/125000)⟩, ⟨259, true, (161239/1000000)⟩, ⟨178, true, (5951/62500)⟩, ⟨137, true, (167867/1000000)⟩, ⟨127, true, (79381/500000)⟩, ⟨17, true, (122777/1000000)⟩, ⟨14, true, (373897/1000000)⟩, ⟨148, true, (172191/1000000)⟩, ⟨358, true, (144201/1000000)⟩, ⟨346, true, (54541/500000)⟩, ⟨29, true, (170583/1000000)⟩, ⟨25, true, (90679/500000)⟩, ⟨145, true, (382981/1000000)⟩, ⟨249, true, (92731/200000)⟩, ⟨38, true, (311613/1000000)⟩, ⟨169, false, (19969/40000)⟩, ⟨578, true, (10627/50000)⟩, ⟨357, true, (304377/1000000)⟩, ⟨257, true, (110411/500000)⟩, ⟨169, true, (67163/200000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 20, 21, 22, 25, 27, 28, 30, 35, 38, 41, 42, 45, 46, 47, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 67, [73, 9, 64], ⟨24, true, (289761/1000000)⟩⟩, ⟨.polynomial 33, [71, 10, 20], ⟨34, true, (305843/1000000)⟩⟩, ⟨.polynomial 35, [7, 17, 55], ⟨15, true, (74429/200000)⟩⟩, ⟨.polynomial 36, [18, 71, 52], ⟨19, true, (308777/1000000)⟩⟩, ⟨.polynomial 38, [32, 18, 57], ⟨125, true, (59073/125000)⟩⟩, ⟨.polynomial 39, [19, 8, 54], ⟨129, true, (367359/1000000)⟩⟩, ⟨.polynomial 69, [33, 19, 59], ⟨135, true, (141311/250000)⟩⟩, ⟨.polynomial 40, [20, 9, 56], ⟨139, true, (473681/1000000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (473681/1000000)⟩, ⟨135, true, (141311/250000)⟩, ⟨129, true, (367359/1000000)⟩, ⟨125, true, (59073/125000)⟩, ⟨19, true, (308777/1000000)⟩, ⟨15, true, (74429/200000)⟩, ⟨34, true, (305843/1000000)⟩, ⟨24, true, (289761/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 42, [62, 8, 57], ⟨149, true, (345621/1000000)⟩⟩, ⟨.polynomial 43, [62, 35, 21], ⟨158, true, (100189/250000)⟩⟩, ⟨.polynomial 44, [22, 59, 11], ⟨189, true, (43787/125000)⟩⟩, ⟨.polynomial 45, [7, 36], ⟨16, true, (158093/1000000)⟩⟩, ⟨.polynomial 84, [41, 52], ⟨69, true, (195083/1000000)⟩⟩, ⟨.polynomial 46, [10], ⟨13, true, (74429/200000)⟩⟩, ⟨.polynomial 47, [36], ⟨134, false, (617019/1000000)⟩⟩, ⟨.polynomial 70, [8], ⟨345, false, (108689/250000)⟩⟩]
def state23 : List Endpoint := [⟨345, false, (108689/250000)⟩, ⟨134, false, (617019/1000000)⟩, ⟨13, true, (74429/200000)⟩, ⟨69, true, (195083/1000000)⟩, ⟨16, true, (158093/1000000)⟩, ⟨189, true, (43787/125000)⟩, ⟨158, true, (100189/250000)⟩, ⟨149, true, (345621/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 80, 25, 89, 40, 82, 75], ⟨368, true, (31567/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 80, 86, 90, 33, 82, 34], ⟨146, true, (265783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 75, 6, 88, 16, 78], ⟨346, true, (54729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [63, 2, 88, 89, 15, 11, 8], ⟨169, true, (171897/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [60, 69, 88, 35, 41, 15, 31], ⟨257, true, (116571/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [61, 70, 89, 36, 41, 15], ⟨279, true, (58347/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [62, 71, 90, 37, 93, 15, 32], ⟨357, true, (308211/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [63, 72, 91, 38, 9, 57], ⟨137, false, (38739/125000)⟩⟩]
def state24 : List Endpoint := [⟨137, false, (38739/125000)⟩, ⟨357, true, (308211/1000000)⟩, ⟨279, true, (58347/500000)⟩, ⟨257, true, (116571/500000)⟩, ⟨169, true, (171897/500000)⟩, ⟨346, true, (54729/500000)⟩, ⟨146, true, (265783/1000000)⟩, ⟨368, true, (31567/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [64, 73, 92, 39, 28, 46, 79], ⟨457, true, (101051/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [65, 74, 93, 40, 31, 15, 75], ⟨578, true, (57757/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 83, 33, 93, 49, 84, 17], ⟨469, true, (281239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 9, 34, 91, 64, 59], ⟨169, false, (498951/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [62, 77, 30, 41, 14, 24], ⟨17, true, (125279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [62, 82, 83, 4, 94, 24], ⟨127, true, (15961/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [63, 83, 84, 5, 90, 23], ⟨137, true, (42033/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [64, 84, 85, 6, 89, 41, 65], ⟨379, false, (400741/1000000)⟩⟩]
def state25 : List Endpoint := [⟨379, false, (400741/1000000)⟩, ⟨137, true, (42033/250000)⟩, ⟨127, true, (15961/100000)⟩, ⟨17, true, (125279/1000000)⟩, ⟨169, false, (498951/1000000)⟩, ⟨469, true, (281239/1000000)⟩, ⟨578, true, (57757/250000)⟩, ⟨457, true, (101051/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [65, 85, 86, 7, 49, 22], ⟨178, true, (19117/200000)⟩⟩, ⟨.polynomial 85, [18, 64], ⟨138, false, (687147/1000000)⟩⟩, ⟨.polynomial 49, [104, 43, 15], ⟨34, true, (306219/1000000)⟩⟩, ⟨.polynomial 51, [105, 104, 18], ⟨38, true, (78067/250000)⟩⟩, ⟨.polynomial 86, [106, 23, 44], ⟨39, true, (428443/1000000)⟩⟩, ⟨.polynomial 71, [42, 8, 90], ⟨15, true, (374647/1000000)⟩⟩, ⟨.polynomial 0, [9, 106, 87], ⟨19, true, (311279/1000000)⟩⟩, ⟨.polynomial 87, [103, 46, 21], ⟨124, true, (48749/100000)⟩⟩]
def state26 : List Endpoint := [⟨124, true, (48749/100000)⟩, ⟨19, true, (311279/1000000)⟩, ⟨15, true, (374647/1000000)⟩, ⟨39, true, (428443/1000000)⟩, ⟨38, true, (78067/250000)⟩, ⟨34, true, (306219/1000000)⟩, ⟨138, false, (687147/1000000)⟩, ⟨178, true, (19117/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨124, true, (48749/100000)⟩, ⟨19, true, (311279/1000000)⟩, ⟨15, true, (374647/1000000)⟩, ⟨39, true, (428443/1000000)⟩, ⟨38, true, (78067/250000)⟩, ⟨34, true, (306219/1000000)⟩, ⟨138, false, (687147/1000000)⟩, ⟨178, true, (19117/200000)⟩, ⟨379, false, (400741/1000000)⟩, ⟨137, true, (42033/250000)⟩, ⟨127, true, (15961/100000)⟩, ⟨169, false, (498951/1000000)⟩, ⟨469, true, (281239/1000000)⟩, ⟨578, true, (57757/250000)⟩, ⟨457, true, (101051/500000)⟩, ⟨137, false, (38739/125000)⟩, ⟨357, true, (308211/1000000)⟩, ⟨279, true, (58347/500000)⟩, ⟨257, true, (116571/500000)⟩, ⟨169, true, (171897/500000)⟩, ⟨368, true, (31567/250000)⟩, ⟨345, false, (108689/250000)⟩, ⟨134, false, (617019/1000000)⟩, ⟨13, true, (74429/200000)⟩, ⟨16, true, (158093/1000000)⟩, ⟨149, true, (345621/1000000)⟩, ⟨24, true, (289761/1000000)⟩, ⟨789, true, (1013/6250)⟩, ⟨379, true, (106407/500000)⟩, ⟨58, true, (105383/250000)⟩, ⟨359, true, (15453/125000)⟩, ⟨358, true, (144201/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 31, 39, 41, 42, 46, 50, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [66, 64, 12], ⟨249, true, (467239/1000000)⟩⟩, ⟨.polynomial 53, [19, 11, 56], ⟨125, true, (60719/125000)⟩⟩, ⟨.polynomial 72, [12, 19, 53], ⟨129, true, (46163/125000)⟩⟩, ⟨.polynomial 54, [19, 12, 58], ⟨135, true, (569343/1000000)⟩⟩, ⟨.polynomial 73, [13, 32, 55], ⟨139, true, (236973/500000)⟩⟩, ⟨.polynomial 1, [19, 61, 60], ⟨145, true, (194051/500000)⟩⟩, ⟨.polynomial 55, [61, 19, 13], ⟨158, true, (419613/1000000)⟩⟩, ⟨.polynomial 56, [14, 58, 34], ⟨189, true, (70133/200000)⟩⟩]
def state27 : List Endpoint := [⟨189, true, (70133/200000)⟩, ⟨158, true, (419613/1000000)⟩, ⟨145, true, (194051/500000)⟩, ⟨139, true, (236973/500000)⟩, ⟨135, true, (569343/1000000)⟩, ⟨129, true, (46163/125000)⟩, ⟨125, true, (60719/125000)⟩, ⟨249, true, (467239/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 74, [83, 37, 81, 10, 51], ⟨25, true, (192967/1000000)⟩⟩, ⟨.polynomial 88, [32, 38, 13, 11, 57], ⟨18, true, (64159/200000)⟩⟩, ⟨.polynomial 75, [36, 7, 85, 9, 50], ⟨29, true, (175207/1000000)⟩⟩, ⟨.polynomial 4, [16, 70, 82, 73, 58], ⟨346, true, (109513/1000000)⟩⟩, ⟨.polynomial 6, [35, 43, 16, 8, 60], ⟨138, true, (271117/1000000)⟩⟩, ⟨.polynomial 77, [76, 0, 74, 9, 35], ⟨358, true, (1501/10000)⟩⟩, ⟨.polynomial 7, [76, 72, 75, 8, 35], ⟨148, true, (177687/1000000)⟩⟩, ⟨.polynomial 10, [38, 40, 16, 77, 51], ⟨14, true, (77211/200000)⟩⟩]
def state28 : List Endpoint := [⟨14, true, (77211/200000)⟩, ⟨148, true, (177687/1000000)⟩, ⟨358, true, (1501/10000)⟩, ⟨138, true, (271117/1000000)⟩, ⟨346, true, (109513/1000000)⟩, ⟨29, true, (175207/1000000)⟩, ⟨18, true, (64159/200000)⟩, ⟨25, true, (192967/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 78, [0, 71, 18, 72, 51], ⟨17, true, (126909/1000000)⟩⟩, ⟨.polynomial 13, [17, 72, 15, 73, 52], ⟨127, true, (162367/1000000)⟩⟩, ⟨.polynomial 14, [80, 73, 14, 74, 53], ⟨137, true, (10551/62500)⟩⟩, ⟨.polynomial 89, [81, 38, 78, 44, 55], ⟨146, true, (133543/500000)⟩⟩, ⟨.polynomial 79, [76, 13, 5, 75, 55], ⟨178, true, (1557/15625)⟩⟩, ⟨.polynomial 90, [25, 79, 50, 82, 58], ⟨48, true, (29221/200000)⟩⟩, ⟨.polynomial 81, [11, 73, 91, 19, 64], ⟨279, true, (118119/1000000)⟩⟩, ⟨.polynomial 91, [26, 76, 92, 53, 31], ⟨59, true, (64059/500000)⟩⟩]
def state29 : List Endpoint := [⟨59, true, (64059/500000)⟩, ⟨279, true, (118119/1000000)⟩, ⟨48, true, (29221/200000)⟩, ⟨178, true, (1557/15625)⟩, ⟨146, true, (133543/500000)⟩, ⟨137, true, (10551/62500)⟩, ⟨127, true, (162367/1000000)⟩, ⟨17, true, (126909/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 15, [23, 77, 1, 81, 56], ⟨259, true, (20387/125000)⟩⟩, ⟨.polynomial 60, [85, 79, 20, 82, 59], ⟨359, true, (124927/1000000)⟩⟩, ⟨.polynomial 61, [88, 96, 11, 97, 87, 50, 32], ⟨46, true, (105341/1000000)⟩⟩, ⟨.polynomial 92, [52, 31, 22, 5, 87, 17, 49], ⟨89, true, (203417/500000)⟩⟩, ⟨.polynomial 62, [51, 92, 23, 102, 29, 96, 73], ⟨126, true, (32887/250000)⟩⟩, ⟨.polynomial 93, [21, 100, 1, 88, 30, 49, 72], ⟨369, true, (2947/20000)⟩⟩, ⟨.polynomial 63, [102, 15, 16, 14, 34, 24, 52], ⟨58, true, (443797/1000000)⟩⟩, ⟨.polynomial 64, [84, 15, 100, 25, 7, 87, 65], ⟨57, true, (80037/500000)⟩⟩]
def state30 : List Endpoint := [⟨57, true, (80037/500000)⟩, ⟨58, true, (443797/1000000)⟩, ⟨369, true, (2947/20000)⟩, ⟨126, true, (32887/250000)⟩, ⟨89, true, (203417/500000)⟩, ⟨46, true, (105341/1000000)⟩, ⟨359, true, (124927/1000000)⟩, ⟨259, true, (20387/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 66, [37, 87, 95, 15, 104, 88, 47], ⟨45, true, (12469/40000)⟩⟩, ⟨.polynomial 29, [105, 84, 29, 102, 56, 86, 77], ⟨379, true, (53911/250000)⟩⟩, ⟨.polynomial 30, [27, 103, 24, 87, 3, 85, 78], ⟨789, true, (173199/1000000)⟩⟩, ⟨.polynomial 31, [98, 86, 29, 1, 97, 88, 73], ⟨479, true, (20273/125000)⟩⟩, ⟨.polynomial 67, [110, 9, 102], ⟨24, true, (291341/1000000)⟩⟩, ⟨.polynomial 33, [108, 10, 25], ⟨34, true, (153927/500000)⟩⟩, ⟨.polynomial 35, [6, 21, 93], ⟨15, true, (379983/1000000)⟩⟩, ⟨.polynomial 36, [22, 108, 90], ⟨19, true, (312909/1000000)⟩⟩]
def state31 : List Endpoint := [⟨19, true, (312909/1000000)⟩, ⟨15, true, (379983/1000000)⟩, ⟨34, true, (153927/500000)⟩, ⟨24, true, (291341/1000000)⟩, ⟨479, true, (20273/125000)⟩, ⟨789, true, (173199/1000000)⟩, ⟨379, true, (53911/250000)⟩, ⟨45, true, (12469/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨19, true, (312909/1000000)⟩, ⟨15, true, (379983/1000000)⟩, ⟨34, true, (153927/500000)⟩, ⟨24, true, (291341/1000000)⟩, ⟨479, true, (20273/125000)⟩, ⟨789, true, (173199/1000000)⟩, ⟨379, true, (53911/250000)⟩, ⟨45, true, (12469/40000)⟩, ⟨57, true, (80037/500000)⟩, ⟨58, true, (443797/1000000)⟩, ⟨369, true, (2947/20000)⟩, ⟨126, true, (32887/250000)⟩, ⟨46, true, (105341/1000000)⟩, ⟨359, true, (124927/1000000)⟩, ⟨259, true, (20387/125000)⟩, ⟨279, true, (118119/1000000)⟩, ⟨178, true, (1557/15625)⟩, ⟨146, true, (133543/500000)⟩, ⟨137, true, (10551/62500)⟩, ⟨127, true, (162367/1000000)⟩, ⟨17, true, (126909/1000000)⟩, ⟨14, true, (77211/200000)⟩, ⟨148, true, (177687/1000000)⟩, ⟨358, true, (1501/10000)⟩, ⟨29, true, (175207/1000000)⟩, ⟨25, true, (192967/1000000)⟩, ⟨145, true, (194051/500000)⟩, ⟨249, true, (467239/1000000)⟩, ⟨38, true, (78067/250000)⟩, ⟨169, false, (498951/1000000)⟩, ⟨578, true, (57757/250000)⟩, ⟨357, true, (308211/1000000)⟩, ⟨257, true, (116571/500000)⟩, ⟨169, true, (171897/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 34, 39, 44, 51, 53, 56, 58, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 94, [68, 11, 17], ⟨124, true, (245817/500000)⟩⟩, ⟨.polynomial 38, [33, 20, 58], ⟨125, true, (488509/1000000)⟩⟩, ⟨.polynomial 39, [21, 17, 55], ⟨129, true, (186743/500000)⟩⟩, ⟨.polynomial 69, [34, 21, 60], ⟨135, true, (570027/1000000)⟩⟩, ⟨.polynomial 40, [22, 10, 57], ⟨139, true, (23873/50000)⟩⟩, ⟨.polynomial 42, [63, 9, 58], ⟨149, true, (43523/125000)⟩⟩, ⟨.polynomial 43, [63, 36, 22], ⟨158, true, (105919/250000)⟩⟩, ⟨.polynomial 44, [23, 60, 12], ⟨189, true, (365847/1000000)⟩⟩]
def state32 : List Endpoint := [⟨189, true, (365847/1000000)⟩, ⟨158, true, (105919/250000)⟩, ⟨149, true, (43523/125000)⟩, ⟨139, true, (23873/50000)⟩, ⟨135, true, (570027/1000000)⟩, ⟨129, true, (186743/500000)⟩, ⟨125, true, (488509/1000000)⟩, ⟨124, true, (245817/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [8, 37], ⟨16, true, (40073/250000)⟩⟩, ⟨.polynomial 84, [42, 53], ⟨69, true, (99859/500000)⟩⟩, ⟨.polynomial 46, [11], ⟨13, true, (379983/1000000)⟩⟩, ⟨.polynomial 47, [37], ⟨134, false, (305949/500000)⟩⟩, ⟨.polynomial 70, [8], ⟨345, false, (429973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 81, 25, 89, 41, 82, 76], ⟨368, true, (3949/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 81, 86, 90, 35, 13, 36], ⟨146, true, (136429/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [64, 76, 6, 88, 17, 79], ⟨346, true, (13719/125000)⟩⟩]
def state33 : List Endpoint := [⟨346, true, (13719/125000)⟩, ⟨146, true, (136429/500000)⟩, ⟨368, true, (3949/31250)⟩, ⟨345, false, (429973/1000000)⟩, ⟨134, false, (305949/500000)⟩, ⟨13, true, (379983/1000000)⟩, ⟨69, true, (99859/500000)⟩, ⟨16, true, (40073/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [64, 2, 88, 89, 16, 11, 8], ⟨169, true, (349803/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [61, 70, 88, 37, 42, 15, 31], ⟨257, true, (120083/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [62, 71, 89, 38, 42, 15], ⟨279, true, (59513/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [63, 72, 90, 39, 93, 15, 32], ⟨357, true, (154993/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [64, 73, 91, 40, 9, 58], ⟨137, false, (308211/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [65, 74, 92, 41, 28, 47, 80], ⟨457, true, (204463/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [66, 75, 93, 42, 31, 15, 76], ⟨578, true, (24083/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 84, 34, 93, 50, 85, 17], ⟨469, true, (141069/500000)⟩⟩]
def state34 : List Endpoint := [⟨469, true, (141069/500000)⟩, ⟨578, true, (24083/100000)⟩, ⟨457, true, (204463/1000000)⟩, ⟨137, false, (308211/1000000)⟩, ⟨357, true, (154993/500000)⟩, ⟨279, true, (59513/500000)⟩, ⟨257, true, (120083/500000)⟩, ⟨169, true, (349803/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [66, 9, 35, 92, 65, 60], ⟨169, false, (49881/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [62, 82, 83, 3, 46, 26], ⟨17, true, (127799/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [63, 83, 84, 4, 25, 24], ⟨127, true, (81759/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [64, 84, 85, 5, 91, 23], ⟨137, true, (16893/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [65, 85, 86, 6, 90, 41, 66], ⟨379, false, (100131/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [66, 86, 87, 7, 51, 22], ⟨178, true, (50163/500000)⟩⟩, ⟨.polynomial 85, [18, 65], ⟨138, false, (170361/250000)⟩⟩, ⟨.polynomial 49, [104, 43, 15], ⟨34, true, (308093/1000000)⟩⟩]
def state35 : List Endpoint := [⟨34, true, (308093/1000000)⟩, ⟨138, false, (170361/250000)⟩, ⟨178, true, (50163/500000)⟩, ⟨379, false, (100131/250000)⟩, ⟨137, true, (16893/100000)⟩, ⟨127, true, (81759/500000)⟩, ⟨17, true, (127799/1000000)⟩, ⟨169, false, (49881/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨34, true, (308093/1000000)⟩, ⟨138, false, (170361/250000)⟩, ⟨178, true, (50163/500000)⟩, ⟨379, false, (100131/250000)⟩, ⟨137, true, (16893/100000)⟩, ⟨127, true, (81759/500000)⟩, ⟨17, true, (127799/1000000)⟩, ⟨169, false, (49881/100000)⟩, ⟨469, true, (141069/500000)⟩, ⟨578, true, (24083/100000)⟩, ⟨457, true, (204463/1000000)⟩, ⟨137, false, (308211/1000000)⟩, ⟨357, true, (154993/500000)⟩, ⟨279, true, (59513/500000)⟩, ⟨257, true, (120083/500000)⟩, ⟨169, true, (349803/1000000)⟩, ⟨146, true, (136429/500000)⟩, ⟨368, true, (3949/31250)⟩, ⟨345, false, (429973/1000000)⟩, ⟨134, false, (305949/500000)⟩, ⟨13, true, (379983/1000000)⟩, ⟨69, true, (99859/500000)⟩, ⟨16, true, (40073/250000)⟩, ⟨149, true, (43523/125000)⟩, ⟨24, true, (291341/1000000)⟩, ⟨789, true, (173199/1000000)⟩, ⟨379, true, (53911/250000)⟩, ⟨57, true, (80037/500000)⟩, ⟨58, true, (443797/1000000)⟩, ⟨369, true, (2947/20000)⟩, ⟨126, true, (32887/250000)⟩, ⟨359, true, (124927/1000000)⟩, ⟨358, true, (1501/10000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 35, 37, 38, 40, 41, 42, 43, 45, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [72, 71, 17], ⟨38, true, (19523/62500)⟩⟩, ⟨.polynomial 86, [73, 22, 30], ⟨39, true, (110017/250000)⟩⟩, ⟨.polynomial 71, [29, 8, 58], ⟨15, true, (380873/1000000)⟩⟩, ⟨.polynomial 0, [9, 73, 55], ⟨19, true, (313799/1000000)⟩⟩, ⟨.polynomial 87, [71, 34, 20], ⟨124, true, (248703/500000)⟩⟩, ⟨.polynomial 52, [72, 70, 13], ⟨249, true, (234069/500000)⟩⟩, ⟨.polynomial 53, [20, 11, 62], ⟨125, true, (124171/250000)⟩⟩, ⟨.polynomial 72, [12, 20, 59], ⟨129, true, (46943/125000)⟩⟩]
def state36 : List Endpoint := [⟨129, true, (46943/125000)⟩, ⟨125, true, (124171/250000)⟩, ⟨249, true, (234069/500000)⟩, ⟨124, true, (248703/500000)⟩, ⟨19, true, (313799/1000000)⟩, ⟨15, true, (380873/1000000)⟩, ⟨39, true, (110017/250000)⟩, ⟨38, true, (19523/62500)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [20, 12, 64], ⟨135, true, (142979/250000)⟩⟩, ⟨.polynomial 73, [13, 35, 61], ⟨139, true, (238787/500000)⟩⟩, ⟨.polynomial 1, [20, 67, 66], ⟨145, true, (390463/1000000)⟩⟩, ⟨.polynomial 55, [67, 20, 13], ⟨158, true, (108539/250000)⟩⟩, ⟨.polynomial 56, [14, 64, 37], ⟨189, true, (14661/40000)⟩⟩, ⟨.polynomial 74, [89, 41, 87, 10, 57], ⟨25, true, (198079/1000000)⟩⟩, ⟨.polynomial 88, [34, 42, 13, 11, 63], ⟨18, true, (168449/500000)⟩⟩, ⟨.polynomial 75, [39, 7, 91, 9, 56], ⟨29, true, (178101/1000000)⟩⟩]
def state37 : List Endpoint := [⟨29, true, (178101/1000000)⟩, ⟨18, true, (168449/500000)⟩, ⟨25, true, (198079/1000000)⟩, ⟨189, true, (14661/40000)⟩, ⟨158, true, (108539/250000)⟩, ⟨145, true, (390463/1000000)⟩, ⟨139, true, (238787/500000)⟩, ⟨135, true, (142979/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 4, [16, 76, 88, 79, 64], ⟨346, true, (109787/1000000)⟩⟩, ⟨.polynomial 6, [37, 49, 16, 8, 66], ⟨138, true, (11043/40000)⟩⟩, ⟨.polynomial 77, [82, 0, 80, 9, 37], ⟨358, true, (152933/1000000)⟩⟩, ⟨.polynomial 7, [82, 78, 81, 8, 37], ⟨148, true, (90087/500000)⟩⟩, ⟨.polynomial 10, [40, 43, 16, 83, 57], ⟨14, true, (393009/1000000)⟩⟩, ⟨.polynomial 78, [0, 77, 18, 78, 57], ⟨17, true, (32277/250000)⟩⟩, ⟨.polynomial 13, [17, 78, 15, 79, 58], ⟨127, true, (33169/200000)⟩⟩, ⟨.polynomial 14, [86, 79, 14, 80, 59], ⟨137, true, (33849/200000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (33849/200000)⟩, ⟨127, true, (33169/200000)⟩, ⟨17, true, (32277/250000)⟩, ⟨14, true, (393009/1000000)⟩, ⟨148, true, (90087/500000)⟩, ⟨358, true, (152933/1000000)⟩, ⟨138, true, (11043/40000)⟩, ⟨346, true, (109787/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 79, [81, 12, 4, 80, 60], ⟨178, true, (102489/1000000)⟩⟩, ⟨.polynomial 90, [24, 84, 53, 87, 63], ⟨48, true, (75279/500000)⟩⟩, ⟨.polynomial 81, [10, 78, 96, 18, 69], ⟨279, true, (1201/10000)⟩⟩, ⟨.polynomial 91, [25, 81, 97, 58, 30], ⟨59, true, (131189/1000000)⟩⟩, ⟨.polynomial 15, [22, 82, 1, 86, 61], ⟨259, true, (81949/500000)⟩⟩, ⟨.polynomial 60, [90, 84, 19, 87, 64], ⟨359, true, (125571/1000000)⟩⟩, ⟨.polynomial 61, [93, 101, 10, 102, 92, 52, 31], ⟨46, true, (53431/500000)⟩⟩, ⟨.polynomial 92, [54, 30, 21, 5, 92, 16, 50], ⟨89, true, (105501/250000)⟩⟩]
def state39 : List Endpoint := [⟨89, true, (105501/250000)⟩, ⟨46, true, (53431/500000)⟩, ⟨359, true, (125571/1000000)⟩, ⟨259, true, (81949/500000)⟩, ⟨59, true, (131189/1000000)⟩, ⟨279, true, (1201/10000)⟩, ⟨48, true, (75279/500000)⟩, ⟨178, true, (102489/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [52, 97, 22, 107, 28, 101, 78], ⟨126, true, (66569/500000)⟩⟩, ⟨.polynomial 93, [20, 105, 1, 93, 29, 50, 77], ⟨369, true, (75847/500000)⟩⟩, ⟨.polynomial 63, [107, 14, 15, 13, 33, 23, 53], ⟨58, true, (454471/1000000)⟩⟩, ⟨.polynomial 64, [89, 14, 105, 24, 7, 92, 70], ⟨57, true, (5071/31250)⟩⟩, ⟨.polynomial 66, [36, 92, 100, 14, 109, 93, 47], ⟨45, true, (63011/200000)⟩⟩, ⟨.polynomial 29, [110, 89, 28, 107, 57, 91, 82], ⟨379, true, (108583/500000)⟩⟩, ⟨.polynomial 30, [26, 108, 23, 92, 3, 90, 83], ⟨789, true, (179243/1000000)⟩⟩, ⟨.polynomial 31, [103, 91, 28, 1, 102, 93, 78], ⟨479, true, (40869/250000)⟩⟩]
def state40 : List Endpoint := [⟨479, true, (40869/250000)⟩, ⟨789, true, (179243/1000000)⟩, ⟨379, true, (108583/500000)⟩, ⟨45, true, (63011/200000)⟩, ⟨57, true, (5071/31250)⟩, ⟨58, true, (454471/1000000)⟩, ⟨369, true, (75847/500000)⟩, ⟨126, true, (66569/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨479, true, (40869/250000)⟩, ⟨789, true, (179243/1000000)⟩, ⟨379, true, (108583/500000)⟩, ⟨45, true, (63011/200000)⟩, ⟨57, true, (5071/31250)⟩, ⟨58, true, (454471/1000000)⟩, ⟨369, true, (75847/500000)⟩, ⟨126, true, (66569/500000)⟩, ⟨46, true, (53431/500000)⟩, ⟨359, true, (125571/1000000)⟩, ⟨259, true, (81949/500000)⟩, ⟨279, true, (1201/10000)⟩, ⟨178, true, (102489/1000000)⟩, ⟨137, true, (33849/200000)⟩, ⟨127, true, (33169/200000)⟩, ⟨17, true, (32277/250000)⟩, ⟨14, true, (393009/1000000)⟩, ⟨148, true, (90087/500000)⟩, ⟨358, true, (152933/1000000)⟩, ⟨346, true, (109787/1000000)⟩, ⟨29, true, (178101/1000000)⟩, ⟨25, true, (198079/1000000)⟩, ⟨145, true, (390463/1000000)⟩, ⟨249, true, (234069/500000)⟩, ⟨38, true, (19523/62500)⟩, ⟨169, false, (49881/100000)⟩, ⟨578, true, (24083/100000)⟩, ⟨357, true, (154993/500000)⟩, ⟨257, true, (120083/500000)⟩, ⟨169, true, (349803/1000000)⟩, ⟨146, true, (136429/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 29, 34, 39, 47, 49, 52, 54, 55, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 67, [73, 8, 65], ⟨24, true, (146431/500000)⟩⟩, ⟨.polynomial 33, [71, 9, 20], ⟨34, true, (309649/1000000)⟩⟩, ⟨.polynomial 35, [6, 17, 56], ⟨15, true, (19219/50000)⟩⟩, ⟨.polynomial 36, [18, 71, 53], ⟨19, true, (78777/250000)⟩⟩, ⟨.polynomial 94, [69, 11, 34], ⟨124, true, (124749/250000)⟩⟩, ⟨.polynomial 38, [33, 19, 59], ⟨125, true, (499011/1000000)⟩⟩, ⟨.polynomial 39, [20, 17, 56], ⟨129, true, (75789/200000)⟩⟩, ⟨.polynomial 69, [34, 20, 61], ⟨135, true, (572231/1000000)⟩⟩]
def state41 : List Endpoint := [⟨135, true, (572231/1000000)⟩, ⟨129, true, (75789/200000)⟩, ⟨125, true, (499011/1000000)⟩, ⟨124, true, (124749/250000)⟩, ⟨19, true, (78777/250000)⟩, ⟨15, true, (19219/50000)⟩, ⟨34, true, (309649/1000000)⟩, ⟨24, true, (146431/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 40, [21, 10, 58], ⟨139, true, (479411/1000000)⟩⟩, ⟨.polynomial 42, [64, 9, 59], ⟨149, true, (87369/250000)⟩⟩, ⟨.polynomial 43, [64, 36, 22], ⟨158, true, (436319/1000000)⟩⟩, ⟨.polynomial 44, [23, 61, 12], ⟨189, true, (93683/250000)⟩⟩, ⟨.polynomial 45, [8, 37], ⟨16, true, (80731/500000)⟩⟩, ⟨.polynomial 84, [42, 54], ⟨69, true, (203209/1000000)⟩⟩, ⟨.polynomial 46, [11], ⟨13, true, (19219/50000)⟩⟩, ⟨.polynomial 47, [37], ⟨134, false, (609537/1000000)⟩⟩]
def state42 : List Endpoint := [⟨134, false, (609537/1000000)⟩, ⟨13, true, (19219/50000)⟩, ⟨69, true, (203209/1000000)⟩, ⟨16, true, (80731/500000)⟩, ⟨189, true, (93683/250000)⟩, ⟨158, true, (436319/1000000)⟩, ⟨149, true, (87369/250000)⟩, ⟨139, true, (479411/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 70, [8], ⟨345, false, (427769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 82, 25, 90, 41, 83, 77], ⟨368, true, (126383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 82, 87, 91, 34, 13, 35], ⟨146, true, (277047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [65, 77, 6, 89, 17, 80], ⟨346, true, (22003/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [65, 2, 89, 90, 16, 11, 8], ⟨169, true, (70619/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [62, 71, 89, 36, 42, 15, 31], ⟨257, true, (30501/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [63, 72, 90, 37, 42, 15], ⟨279, true, (60419/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [64, 73, 91, 38, 94, 15, 32], ⟨357, true, (310829/1000000)⟩⟩]
def state43 : List Endpoint := [⟨357, true, (310829/1000000)⟩, ⟨279, true, (60419/500000)⟩, ⟨257, true, (30501/125000)⟩, ⟨169, true, (70619/200000)⟩, ⟨346, true, (22003/200000)⟩, ⟨146, true, (277047/1000000)⟩, ⟨368, true, (126383/1000000)⟩, ⟨345, false, (427769/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [65, 74, 92, 39, 9, 59], ⟨137, false, (307257/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [66, 75, 93, 40, 28, 47, 81], ⟨457, true, (205697/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [67, 76, 94, 41, 31, 15, 77], ⟨578, true, (3842/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 85, 34, 94, 50, 86, 17], ⟨469, true, (282459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [67, 9, 35, 93, 66, 61], ⟨169, false, (124683/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [63, 83, 84, 3, 45, 26], ⟨17, true, (129693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [64, 84, 85, 4, 25, 24], ⟨127, true, (166499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [65, 85, 86, 5, 92, 23], ⟨137, true, (169297/1000000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (169297/1000000)⟩, ⟨127, true, (166499/1000000)⟩, ⟨17, true, (129693/1000000)⟩, ⟨169, false, (124683/250000)⟩, ⟨469, true, (282459/1000000)⟩, ⟨578, true, (3842/15625)⟩, ⟨457, true, (205697/1000000)⟩, ⟨137, false, (307257/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [66, 86, 87, 6, 91, 41, 67], ⟨379, false, (12513/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [67, 87, 88, 7, 50, 22], ⟨178, true, (2057/20000)⟩⟩, ⟨.polynomial 85, [18, 66], ⟨138, false, (339407/500000)⟩⟩, ⟨.polynomial 49, [105, 43, 15], ⟨34, true, (309877/1000000)⟩⟩, ⟨.polynomial 51, [106, 105, 18], ⟨38, true, (312383/1000000)⟩⟩, ⟨.polynomial 86, [107, 23, 43], ⟨39, true, (447903/1000000)⟩⟩, ⟨.polynomial 71, [42, 8, 92], ⟨15, true, (76993/200000)⟩⟩, ⟨.polynomial 0, [9, 107, 89], ⟨19, true, (315693/1000000)⟩⟩]
def state45 : List Endpoint := [⟨19, true, (315693/1000000)⟩, ⟨15, true, (76993/200000)⟩, ⟨39, true, (447903/1000000)⟩, ⟨38, true, (312383/1000000)⟩, ⟨34, true, (309877/1000000)⟩, ⟨138, false, (339407/500000)⟩, ⟨178, true, (2057/20000)⟩, ⟨379, false, (12513/31250)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨19, true, (315693/1000000)⟩, ⟨15, true, (76993/200000)⟩, ⟨39, true, (447903/1000000)⟩, ⟨38, true, (312383/1000000)⟩, ⟨34, true, (309877/1000000)⟩, ⟨138, false, (339407/500000)⟩, ⟨178, true, (2057/20000)⟩, ⟨379, false, (12513/31250)⟩, ⟨137, true, (169297/1000000)⟩, ⟨127, true, (166499/1000000)⟩, ⟨169, false, (124683/250000)⟩, ⟨469, true, (282459/1000000)⟩, ⟨578, true, (3842/15625)⟩, ⟨457, true, (205697/1000000)⟩, ⟨137, false, (307257/1000000)⟩, ⟨357, true, (310829/1000000)⟩, ⟨279, true, (60419/500000)⟩, ⟨257, true, (30501/125000)⟩, ⟨169, true, (70619/200000)⟩, ⟨146, true, (277047/1000000)⟩, ⟨368, true, (126383/1000000)⟩, ⟨345, false, (427769/1000000)⟩, ⟨134, false, (609537/1000000)⟩, ⟨13, true, (19219/50000)⟩, ⟨16, true, (80731/500000)⟩, ⟨149, true, (87369/250000)⟩, ⟨24, true, (146431/500000)⟩, ⟨789, true, (179243/1000000)⟩, ⟨379, true, (108583/500000)⟩, ⟨58, true, (454471/1000000)⟩, ⟨126, true, (66569/500000)⟩, ⟨359, true, (125571/1000000)⟩, ⟨358, true, (152933/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 30, 39, 41, 42, 45, 47, 49, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 87, [67, 30, 19], ⟨124, true, (100637/200000)⟩⟩, ⟨.polynomial 52, [68, 66, 12], ⟨249, true, (468459/1000000)⟩⟩, ⟨.polynomial 53, [19, 11, 58], ⟨125, true, (503507/1000000)⟩⟩, ⟨.polynomial 72, [12, 19, 55], ⟨129, true, (380337/1000000)⟩⟩, ⟨.polynomial 54, [19, 12, 60], ⟨135, true, (286563/500000)⟩⟩, ⟨.polynomial 73, [13, 33, 57], ⟨139, true, (479463/1000000)⟩⟩, ⟨.polynomial 1, [19, 63, 62], ⟨145, true, (391697/1000000)⟩⟩, ⟨.polynomial 55, [63, 19, 13], ⟨158, true, (220869/500000)⟩⟩]
def state46 : List Endpoint := [⟨158, true, (220869/500000)⟩, ⟨145, true, (391697/1000000)⟩, ⟨139, true, (479463/1000000)⟩, ⟨135, true, (286563/500000)⟩, ⟨129, true, (380337/1000000)⟩, ⟨125, true, (503507/1000000)⟩, ⟨249, true, (468459/1000000)⟩, ⟨124, true, (100637/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [14, 60, 35], ⟨189, true, (375093/1000000)⟩⟩, ⟨.polynomial 74, [85, 38, 83, 10, 53], ⟨25, true, (12559/62500)⟩⟩, ⟨.polynomial 88, [33, 39, 13, 11, 59], ⟨18, true, (345493/1000000)⟩⟩, ⟨.polynomial 75, [37, 7, 87, 9, 52], ⟨29, true, (36087/200000)⟩⟩, ⟨.polynomial 4, [16, 72, 84, 75, 60], ⟨346, true, (3439/31250)⟩⟩, ⟨.polynomial 6, [36, 45, 16, 8, 62], ⟨138, true, (17411/62500)⟩⟩, ⟨.polynomial 77, [78, 0, 76, 9, 36], ⟨358, true, (15431/100000)⟩⟩, ⟨.polynomial 7, [78, 74, 77, 8, 36], ⟨148, true, (181371/1000000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (181371/1000000)⟩, ⟨358, true, (15431/100000)⟩, ⟨138, true, (17411/62500)⟩, ⟨346, true, (3439/31250)⟩, ⟨29, true, (36087/200000)⟩, ⟨18, true, (345493/1000000)⟩, ⟨25, true, (12559/62500)⟩, ⟨189, true, (375093/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 10, [39, 41, 16, 79, 53], ⟨14, true, (198581/500000)⟩⟩, ⟨.polynomial 78, [0, 73, 18, 74, 53], ⟨17, true, (130483/1000000)⟩⟩, ⟨.polynomial 13, [17, 74, 15, 75, 54], ⟨127, true, (41987/250000)⟩⟩, ⟨.polynomial 14, [82, 75, 14, 76, 55], ⟨137, true, (169447/1000000)⟩⟩, ⟨.polynomial 79, [77, 12, 4, 76, 56], ⟨178, true, (51977/500000)⟩⟩, ⟨.polynomial 90, [24, 80, 50, 83, 59], ⟨48, true, (152687/1000000)⟩⟩, ⟨.polynomial 81, [10, 74, 92, 18, 65], ⟨279, true, (121647/1000000)⟩⟩, ⟨.polynomial 91, [25, 77, 93, 54, 30], ⟨59, true, (66597/500000)⟩⟩]
def state48 : List Endpoint := [⟨59, true, (66597/500000)⟩, ⟨279, true, (121647/1000000)⟩, ⟨48, true, (152687/1000000)⟩, ⟨178, true, (51977/500000)⟩, ⟨137, true, (169447/1000000)⟩, ⟨127, true, (41987/250000)⟩, ⟨17, true, (130483/1000000)⟩, ⟨14, true, (198581/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 15, [22, 78, 1, 82, 57], ⟨259, true, (164419/1000000)⟩⟩, ⟨.polynomial 60, [86, 80, 19, 83, 60], ⟨359, true, (62953/500000)⟩⟩, ⟨.polynomial 61, [89, 97, 10, 98, 88, 50, 31], ⟨46, true, (269/2500)⟩⟩, ⟨.polynomial 92, [52, 30, 21, 5, 88, 16, 49], ⟨89, true, (429697/1000000)⟩⟩, ⟨.polynomial 62, [51, 93, 22, 103, 28, 97, 74], ⟨126, true, (33517/250000)⟩⟩, ⟨.polynomial 93, [20, 101, 1, 89, 29, 49, 73], ⟨369, true, (38513/250000)⟩⟩, ⟨.polynomial 63, [103, 14, 15, 13, 33, 23, 52], ⟨58, true, (22993/50000)⟩⟩, ⟨.polynomial 64, [85, 14, 101, 24, 7, 88, 66], ⟨57, true, (163583/1000000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (163583/1000000)⟩, ⟨58, true, (22993/50000)⟩, ⟨369, true, (38513/250000)⟩, ⟨126, true, (33517/250000)⟩, ⟨89, true, (429697/1000000)⟩, ⟨46, true, (269/2500)⟩, ⟨359, true, (62953/500000)⟩, ⟨259, true, (164419/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 66, [36, 88, 96, 14, 105, 89, 46], ⟨45, true, (79307/250000)⟩⟩, ⟨.polynomial 29, [106, 85, 28, 103, 56, 87, 78], ⟨379, true, (108993/500000)⟩⟩, ⟨.polynomial 30, [26, 104, 23, 88, 3, 86, 79], ⟨789, true, (182397/1000000)⟩⟩, ⟨.polynomial 31, [99, 87, 28, 1, 98, 89, 74], ⟨479, true, (82083/500000)⟩⟩, ⟨.polynomial 67, [111, 9, 103], ⟨24, true, (367/1250)⟩⟩, ⟨.polynomial 33, [109, 10, 24], ⟨34, true, (38831/125000)⟩⟩, ⟨.polynomial 35, [6, 20, 94], ⟨15, true, (193533/500000)⟩⟩, ⟨.polynomial 36, [21, 109, 91], ⟨19, true, (316483/1000000)⟩⟩]
def state50 : List Endpoint := [⟨19, true, (316483/1000000)⟩, ⟨15, true, (193533/500000)⟩, ⟨34, true, (38831/125000)⟩, ⟨24, true, (367/1250)⟩, ⟨479, true, (82083/500000)⟩, ⟨789, true, (182397/1000000)⟩, ⟨379, true, (108993/500000)⟩, ⟨45, true, (79307/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨19, true, (316483/1000000)⟩, ⟨15, true, (193533/500000)⟩, ⟨34, true, (38831/125000)⟩, ⟨24, true, (367/1250)⟩, ⟨479, true, (82083/500000)⟩, ⟨789, true, (182397/1000000)⟩, ⟨379, true, (108993/500000)⟩, ⟨45, true, (79307/250000)⟩, ⟨57, true, (163583/1000000)⟩, ⟨58, true, (22993/50000)⟩, ⟨369, true, (38513/250000)⟩, ⟨126, true, (33517/250000)⟩, ⟨46, true, (269/2500)⟩, ⟨359, true, (62953/500000)⟩, ⟨259, true, (164419/1000000)⟩, ⟨279, true, (121647/1000000)⟩, ⟨178, true, (51977/500000)⟩, ⟨137, true, (169447/1000000)⟩, ⟨127, true, (41987/250000)⟩, ⟨17, true, (130483/1000000)⟩, ⟨14, true, (198581/500000)⟩, ⟨148, true, (181371/1000000)⟩, ⟨358, true, (15431/100000)⟩, ⟨29, true, (36087/200000)⟩, ⟨25, true, (12559/62500)⟩, ⟨145, true, (391697/1000000)⟩, ⟨249, true, (468459/1000000)⟩, ⟨38, true, (312383/1000000)⟩, ⟨169, false, (124683/250000)⟩, ⟨578, true, (3842/15625)⟩, ⟨357, true, (310829/1000000)⟩, ⟨257, true, (30501/125000)⟩, ⟨169, true, (70619/200000)⟩, ⟨146, true, (277047/1000000)⟩, ⟨134, false, (609537/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 28, 30, 33, 38, 43, 50, 52, 55, 57, 58, 59, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 94, [69, 11, 33], ⟨124, true, (100823/200000)⟩⟩, ⟨.polynomial 38, [32, 19, 59], ⟨125, true, (126239/250000)⟩⟩, ⟨.polynomial 39, [20, 17, 56], ⟨129, true, (76519/200000)⟩⟩, ⟨.polynomial 95, [37, 39, 24], ⟨138, false, (338583/500000)⟩⟩, ⟨.polynomial 69, [34, 21, 62], ⟨135, true, (143319/250000)⟩⟩, ⟨.polynomial 40, [22, 11, 59], ⟨139, true, (480433/1000000)⟩⟩, ⟨.polynomial 42, [65, 10, 60], ⟨149, true, (175083/500000)⟩⟩, ⟨.polynomial 43, [65, 36, 23], ⟨158, true, (221421/500000)⟩⟩]
def state51 : List Endpoint := [⟨158, true, (221421/500000)⟩, ⟨149, true, (175083/500000)⟩, ⟨139, true, (480433/1000000)⟩, ⟨135, true, (143319/250000)⟩, ⟨138, false, (338583/500000)⟩, ⟨129, true, (76519/200000)⟩, ⟨125, true, (126239/250000)⟩, ⟨124, true, (100823/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 44, [24, 62, 13], ⟨189, true, (379351/1000000)⟩⟩, ⟨.polynomial 45, [9, 37], ⟨16, true, (162191/1000000)⟩⟩, ⟨.polynomial 84, [42, 55], ⟨69, true, (205121/1000000)⟩⟩, ⟨.polynomial 46, [12], ⟨13, true, (193533/500000)⟩⟩, ⟨.polynomial 47, [37], ⟨134, false, (608303/1000000)⟩⟩, ⟨.polynomial 70, [8], ⟨345, false, (106681/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 83, 26, 91, 41, 84, 78], ⟨368, true, (63193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 83, 88, 92, 35, 14, 36], ⟨146, true, (139749/500000)⟩⟩]
def state52 : List Endpoint := [⟨146, true, (139749/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨345, false, (106681/250000)⟩, ⟨134, false, (608303/1000000)⟩, ⟨13, true, (193533/500000)⟩, ⟨69, true, (205121/1000000)⟩, ⟨16, true, (162191/1000000)⟩, ⟨189, true, (379351/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [66, 78, 6, 90, 18, 81], ⟨346, true, (110161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [66, 2, 90, 91, 17, 11, 8], ⟨169, true, (4437/12500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [63, 72, 90, 37, 42, 16, 32], ⟨257, true, (123107/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [64, 73, 91, 38, 42, 16], ⟨279, true, (15267/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [65, 74, 92, 39, 95, 15, 33], ⟨357, true, (62249/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [66, 75, 93, 40, 9, 60], ⟨137, false, (12267/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [67, 76, 94, 41, 29, 47, 82], ⟨457, true, (51609/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [68, 77, 95, 42, 32, 15, 78], ⟨578, true, (31059/125000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (31059/125000)⟩, ⟨457, true, (51609/250000)⟩, ⟨137, false, (12267/40000)⟩, ⟨357, true, (62249/200000)⟩, ⟨279, true, (15267/125000)⟩, ⟨257, true, (123107/500000)⟩, ⟨169, true, (4437/12500)⟩, ⟨346, true, (110161/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [68, 86, 35, 95, 50, 87, 17], ⟨469, true, (282607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [68, 9, 36, 94, 67, 62], ⟨169, false, (249343/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [64, 84, 85, 3, 46, 27], ⟨17, true, (65417/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [65, 85, 86, 4, 26, 25], ⟨127, true, (21043/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [66, 86, 87, 5, 93, 23], ⟨137, true, (2648/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [67, 87, 88, 6, 92, 42, 68], ⟨379, false, (10009/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [68, 88, 89, 7, 51, 22], ⟨178, true, (52069/500000)⟩⟩, ⟨.polynomial 49, [105, 43, 14], ⟨34, true, (310761/1000000)⟩⟩]
def state54 : List Endpoint := [⟨34, true, (310761/1000000)⟩, ⟨178, true, (52069/500000)⟩, ⟨379, false, (10009/25000)⟩, ⟨137, true, (2648/15625)⟩, ⟨127, true, (21043/125000)⟩, ⟨17, true, (65417/500000)⟩, ⟨169, false, (249343/500000)⟩, ⟨469, true, (282607/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨34, true, (310761/1000000)⟩, ⟨178, true, (52069/500000)⟩, ⟨379, false, (10009/25000)⟩, ⟨137, true, (2648/15625)⟩, ⟨127, true, (21043/125000)⟩, ⟨17, true, (65417/500000)⟩, ⟨169, false, (249343/500000)⟩, ⟨469, true, (282607/1000000)⟩, ⟨578, true, (31059/125000)⟩, ⟨457, true, (51609/250000)⟩, ⟨137, false, (12267/40000)⟩, ⟨357, true, (62249/200000)⟩, ⟨279, true, (15267/125000)⟩, ⟨257, true, (123107/500000)⟩, ⟨169, true, (4437/12500)⟩, ⟨146, true, (139749/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨345, false, (106681/250000)⟩, ⟨134, false, (608303/1000000)⟩, ⟨13, true, (193533/500000)⟩, ⟨69, true, (205121/1000000)⟩, ⟨16, true, (162191/1000000)⟩, ⟨149, true, (175083/500000)⟩, ⟨138, false, (338583/500000)⟩, ⟨24, true, (367/1250)⟩, ⟨789, true, (182397/1000000)⟩, ⟨379, true, (108993/500000)⟩, ⟨57, true, (163583/1000000)⟩, ⟨58, true, (22993/50000)⟩, ⟨369, true, (38513/250000)⟩, ⟨126, true, (33517/250000)⟩, ⟨359, true, (62953/500000)⟩, ⟨358, true, (15431/100000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (29192626627/62500000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 28, 35, 37, 38, 40, 41, 42, 43, 45, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [70, 69, 16], ⟨38, true, (156193/500000)⟩⟩, ⟨.polynomial 86, [71, 21, 30], ⟨39, true, (452173/1000000)⟩⟩, ⟨.polynomial 71, [29, 7, 57], ⟨15, true, (387417/1000000)⟩⟩, ⟨.polynomial 0, [8, 71, 54], ⟨19, true, (158417/500000)⟩⟩, ⟨.polynomial 87, [70, 34, 19], ⟨124, true, (253283/500000)⟩⟩, ⟨.polynomial 52, [71, 69, 12], ⟨249, true, (468607/1000000)⟩⟩, ⟨.polynomial 53, [19, 10, 61], ⟨125, true, (253779/500000)⟩⟩, ⟨.polynomial 72, [11, 19, 58], ⟨129, true, (9587/25000)⟩⟩]
def state55 : List Endpoint := [⟨129, true, (9587/25000)⟩, ⟨125, true, (253779/500000)⟩, ⟨249, true, (468607/1000000)⟩, ⟨124, true, (253283/500000)⟩, ⟨19, true, (158417/500000)⟩, ⟨15, true, (387417/1000000)⟩, ⟨39, true, (452173/1000000)⟩, ⟨38, true, (156193/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [19, 11, 63], ⟨135, true, (573717/1000000)⟩⟩, ⟨.polynomial 73, [12, 35, 60], ⟨139, true, (240229/500000)⟩⟩, ⟨.polynomial 1, [19, 66, 65], ⟨145, true, (98109/250000)⟩⟩, ⟨.polynomial 55, [66, 19, 12], ⟨158, true, (44561/100000)⟩⟩, ⟨.polynomial 56, [13, 63, 37], ⟨189, true, (75907/200000)⟩⟩, ⟨.polynomial 74, [87, 41, 85, 10, 57], ⟨25, true, (25317/125000)⟩⟩, ⟨.polynomial 88, [33, 42, 13, 11, 63], ⟨18, true, (70053/200000)⟩⟩, ⟨.polynomial 75, [39, 7, 89, 9, 56], ⟨29, true, (181853/1000000)⟩⟩]
def state56 : List Endpoint := [⟨29, true, (181853/1000000)⟩, ⟨18, true, (70053/200000)⟩, ⟨25, true, (25317/125000)⟩, ⟨189, true, (75907/200000)⟩, ⟨158, true, (44561/100000)⟩, ⟨145, true, (98109/250000)⟩, ⟨139, true, (240229/500000)⟩, ⟨135, true, (573717/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 4, [16, 75, 86, 78, 64], ⟨346, true, (55089/500000)⟩⟩, ⟨.polynomial 6, [36, 49, 16, 8, 66], ⟨138, true, (2799/10000)⟩⟩, ⟨.polynomial 77, [81, 0, 79, 9, 36], ⟨358, true, (19379/125000)⟩⟩, ⟨.polynomial 7, [81, 77, 80, 8, 36], ⟨148, true, (22747/125000)⟩⟩, ⟨.polynomial 10, [39, 42, 16, 82, 57], ⟨14, true, (399641/1000000)⟩⟩, ⟨.polynomial 78, [0, 76, 18, 77, 57], ⟨17, true, (65653/500000)⟩⟩, ⟨.polynomial 13, [17, 77, 15, 78, 58], ⟨127, true, (169187/1000000)⟩⟩, ⟨.polynomial 14, [85, 78, 14, 79, 59], ⟨137, true, (33909/200000)⟩⟩]
def state57 : List Endpoint := [⟨137, true, (33909/200000)⟩, ⟨127, true, (169187/1000000)⟩, ⟨17, true, (65653/500000)⟩, ⟨14, true, (399641/1000000)⟩, ⟨148, true, (22747/125000)⟩, ⟨358, true, (19379/125000)⟩, ⟨138, true, (2799/10000)⟩, ⟨346, true, (55089/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 79, [80, 12, 4, 79, 60], ⟨178, true, (104701/1000000)⟩⟩, ⟨.polynomial 90, [24, 83, 53, 86, 63], ⟨48, true, (961/6250)⟩⟩, ⟨.polynomial 81, [10, 77, 94, 18, 69], ⟨279, true, (30659/250000)⟩⟩, ⟨.polynomial 91, [25, 80, 95, 58, 29], ⟨59, true, (67141/500000)⟩⟩, ⟨.polynomial 15, [22, 81, 1, 85, 61], ⟨259, true, (2574/15625)⟩⟩, ⟨.polynomial 60, [89, 83, 19, 86, 64], ⟨359, true, (63041/500000)⟩⟩, ⟨.polynomial 61, [92, 99, 10, 100, 91, 51, 53], ⟨46, true, (21609/200000)⟩⟩, ⟨.polynomial 92, [53, 30, 21, 5, 91, 16, 49], ⟨89, true, (108457/250000)⟩⟩]
def state58 : List Endpoint := [⟨89, true, (108457/250000)⟩, ⟨46, true, (21609/200000)⟩, ⟨359, true, (63041/500000)⟩, ⟨259, true, (2574/15625)⟩, ⟨59, true, (67141/500000)⟩, ⟨279, true, (30659/250000)⟩, ⟨48, true, (961/6250)⟩, ⟨178, true, (104701/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 62, [51, 96, 22, 105, 28, 99, 78], ⟨126, true, (16827/125000)⟩⟩, ⟨.polynomial 93, [20, 103, 1, 92, 29, 49, 77], ⟨369, true, (155317/1000000)⟩⟩, ⟨.polynomial 63, [105, 14, 15, 13, 33, 23, 52], ⟨58, true, (462807/1000000)⟩⟩, ⟨.polynomial 64, [88, 14, 103, 24, 7, 91, 70], ⟨57, true, (164347/1000000)⟩⟩, ⟨.polynomial 66, [36, 91, 99, 14, 107, 92, 46], ⟨45, true, (31849/100000)⟩⟩, ⟨.polynomial 29, [108, 88, 28, 105, 56, 90, 82], ⟨379, true, (109233/500000)⟩⟩, ⟨.polynomial 30, [26, 106, 23, 91, 3, 89, 83], ⟨789, true, (46023/250000)⟩⟩, ⟨.polynomial 31, [102, 90, 28, 1, 101, 92, 78], ⟨479, true, (5143/31250)⟩⟩]
def state59 : List Endpoint := [⟨479, true, (5143/31250)⟩, ⟨789, true, (46023/250000)⟩, ⟨379, true, (109233/500000)⟩, ⟨45, true, (31849/100000)⟩, ⟨57, true, (164347/1000000)⟩, ⟨58, true, (462807/1000000)⟩, ⟨369, true, (155317/1000000)⟩, ⟨126, true, (16827/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨479, true, (5143/31250)⟩, ⟨789, true, (46023/250000)⟩, ⟨379, true, (109233/500000)⟩, ⟨45, true, (31849/100000)⟩, ⟨57, true, (164347/1000000)⟩, ⟨58, true, (462807/1000000)⟩, ⟨369, true, (155317/1000000)⟩, ⟨126, true, (16827/125000)⟩, ⟨46, true, (21609/200000)⟩, ⟨359, true, (63041/500000)⟩, ⟨259, true, (2574/15625)⟩, ⟨279, true, (30659/250000)⟩, ⟨178, true, (104701/1000000)⟩, ⟨137, true, (33909/200000)⟩, ⟨127, true, (169187/1000000)⟩, ⟨17, true, (65653/500000)⟩, ⟨14, true, (399641/1000000)⟩, ⟨148, true, (22747/125000)⟩, ⟨358, true, (19379/125000)⟩, ⟨346, true, (55089/500000)⟩, ⟨29, true, (181853/1000000)⟩, ⟨25, true, (25317/125000)⟩, ⟨145, true, (98109/250000)⟩, ⟨249, true, (468607/1000000)⟩, ⟨38, true, (156193/500000)⟩, ⟨169, false, (249343/500000)⟩, ⟨578, true, (31059/125000)⟩, ⟨357, true, (62249/200000)⟩, ⟨257, true, (123107/500000)⟩, ⟨169, true, (4437/12500)⟩, ⟨146, true, (139749/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨134, false, (608303/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 29, 34, 39, 46, 48, 51, 53, 54, 55, 56, 58, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 67, [72, 8, 65], ⟨24, true, (58809/200000)⟩⟩, ⟨.polynomial 33, [70, 9, 20], ⟨34, true, (311223/1000000)⟩⟩, ⟨.polynomial 35, [6, 17, 56], ⟨15, true, (388653/1000000)⟩⟩, ⟨.polynomial 36, [18, 70, 53], ⟨19, true, (158653/500000)⟩⟩, ⟨.polynomial 94, [69, 11, 34], ⟨124, true, (253557/500000)⟩⟩, ⟨.polynomial 38, [33, 19, 59], ⟨125, true, (508401/1000000)⟩⟩, ⟨.polynomial 39, [20, 17, 56], ⟨129, true, (384823/1000000)⟩⟩, ⟨.polynomial 95, [39, 41, 24], ⟨138, false, (675327/1000000)⟩⟩]
def state60 : List Endpoint := [⟨138, false, (675327/1000000)⟩, ⟨129, true, (384823/1000000)⟩, ⟨125, true, (508401/1000000)⟩, ⟨124, true, (253557/500000)⟩, ⟨19, true, (158653/500000)⟩, ⟨15, true, (388653/1000000)⟩, ⟨34, true, (311223/1000000)⟩, ⟨24, true, (58809/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 69, [35, 21, 62], ⟨135, true, (57379/100000)⟩⟩, ⟨.polynomial 40, [22, 11, 59], ⟨139, true, (481011/1000000)⟩⟩, ⟨.polynomial 42, [65, 10, 60], ⟨149, true, (21911/62500)⟩⟩, ⟨.polynomial 43, [65, 37, 23], ⟨158, true, (446173/1000000)⟩⟩, ⟨.polynomial 44, [24, 62, 13], ⟨189, true, (381793/1000000)⟩⟩, ⟨.polynomial 45, [9, 38], ⟨16, true, (162627/1000000)⟩⟩, ⟨.polynomial 84, [43, 56], ⟨69, true, (41241/200000)⟩⟩, ⟨.polynomial 46, [12], ⟨13, true, (388653/1000000)⟩⟩]
def state61 : List Endpoint := [⟨13, true, (388653/1000000)⟩, ⟨69, true, (41241/200000)⟩, ⟨16, true, (162627/1000000)⟩, ⟨189, true, (381793/1000000)⟩, ⟨158, true, (446173/1000000)⟩, ⟨149, true, (21911/62500)⟩, ⟨139, true, (481011/1000000)⟩, ⟨135, true, (57379/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 47, [38], ⟨134, false, (151891/250000)⟩⟩, ⟨.polynomial 70, [8], ⟨345, false, (42621/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 82, 86, 90, 34, 13, 35], ⟨146, true, (3511/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [66, 77, 5, 88, 17, 80], ⟨346, true, (22049/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [66, 51, 88, 89, 16, 10, 7], ⟨169, true, (22251/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [63, 71, 88, 36, 42, 15, 31], ⟨257, true, (123743/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [64, 72, 89, 37, 42, 15], ⟨279, true, (122927/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [65, 73, 90, 38, 93, 14, 32], ⟨357, true, (9733/31250)⟩⟩]
def state62 : List Endpoint := [⟨357, true, (9733/31250)⟩, ⟨279, true, (122927/1000000)⟩, ⟨257, true, (123743/500000)⟩, ⟨169, true, (22251/62500)⟩, ⟨346, true, (22049/200000)⟩, ⟨146, true, (3511/12500)⟩, ⟨345, false, (42621/100000)⟩, ⟨134, false, (151891/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [66, 74, 91, 39, 8, 61], ⟨137, false, (30633/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [67, 75, 92, 40, 28, 47, 81], ⟨457, true, (206871/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [68, 76, 93, 41, 31, 14, 77], ⟨578, true, (124917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [68, 85, 34, 93, 50, 86, 16], ⟨469, true, (4417/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [68, 9, 35, 93, 67, 63], ⟨169, false, (498659/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [65, 83, 84, 3, 45, 26], ⟨17, true, (16439/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [66, 84, 85, 4, 25, 24], ⟨127, true, (8471/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [67, 85, 86, 5, 92, 22], ⟨137, true, (84779/500000)⟩⟩]
def state63 : List Endpoint := [⟨137, true, (84779/500000)⟩, ⟨127, true, (8471/50000)⟩, ⟨17, true, (16439/125000)⟩, ⟨169, false, (498659/1000000)⟩, ⟨469, true, (4417/15625)⟩, ⟨578, true, (124917/500000)⟩, ⟨457, true, (206871/1000000)⟩, ⟨137, false, (30633/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [68, 86, 87, 6, 91, 41, 69], ⟨379, false, (400331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [69, 87, 88, 7, 50, 21], ⟨178, true, (20959/200000)⟩⟩, ⟨.polynomial 49, [103, 42, 14], ⟨34, true, (31129/100000)⟩⟩, ⟨.polynomial 86, [104, 20, 41], ⟨39, true, (227261/500000)⟩⟩, ⟨.polynomial 71, [40, 6, 90], ⟨15, true, (388859/1000000)⟩⟩, ⟨.polynomial 0, [7, 104, 87], ⟨19, true, (39689/125000)⟩⟩, ⟨.polynomial 87, [103, 45, 19], ⟨124, true, (31781/62500)⟩⟩, ⟨.polynomial 52, [104, 102, 11], ⟨249, true, (29293/62500)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (29293/62500)⟩, ⟨124, true, (31781/62500)⟩, ⟨19, true, (39689/125000)⟩, ⟨15, true, (388859/1000000)⟩, ⟨39, true, (227261/500000)⟩, ⟨34, true, (31129/100000)⟩, ⟨178, true, (20959/200000)⟩, ⟨379, false, (400331/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨249, true, (29293/62500)⟩, ⟨124, true, (31781/62500)⟩, ⟨19, true, (39689/125000)⟩, ⟨15, true, (388859/1000000)⟩, ⟨39, true, (227261/500000)⟩, ⟨34, true, (31129/100000)⟩, ⟨178, true, (20959/200000)⟩, ⟨379, false, (400331/1000000)⟩, ⟨137, true, (84779/500000)⟩, ⟨127, true, (8471/50000)⟩, ⟨169, false, (498659/1000000)⟩, ⟨578, true, (124917/500000)⟩, ⟨457, true, (206871/1000000)⟩, ⟨137, false, (30633/100000)⟩, ⟨357, true, (9733/31250)⟩, ⟨279, true, (122927/1000000)⟩, ⟨257, true, (123743/500000)⟩, ⟨169, true, (22251/62500)⟩, ⟨146, true, (3511/12500)⟩, ⟨345, false, (42621/100000)⟩, ⟨134, false, (151891/250000)⟩, ⟨13, true, (388653/1000000)⟩, ⟨16, true, (162627/1000000)⟩, ⟨149, true, (21911/62500)⟩, ⟨138, false, (675327/1000000)⟩, ⟨24, true, (58809/200000)⟩, ⟨789, true, (46023/250000)⟩, ⟨379, true, (109233/500000)⟩, ⟨58, true, (462807/1000000)⟩, ⟨359, true, (63041/500000)⟩, ⟨14, true, (399641/1000000)⟩, ⟨148, true, (22747/125000)⟩, ⟨358, true, (19379/125000)⟩, ⟨38, true, (156193/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 29, 32, 39, 41, 42, 45, 49, 56, 57, 58, 64, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 53, [16, 9, 56], ⟨125, true, (254953/500000)⟩⟩, ⟨.polynomial 72, [10, 16, 53], ⟨129, true, (385347/1000000)⟩⟩, ⟨.polynomial 54, [16, 10, 58], ⟨135, true, (287007/500000)⟩⟩, ⟨.polynomial 73, [11, 30, 55], ⟨139, true, (7516/15625)⟩⟩, ⟨.polynomial 1, [16, 61, 60], ⟨145, true, (392871/1000000)⟩⟩, ⟨.polynomial 55, [61, 16, 11], ⟨158, true, (447629/1000000)⟩⟩, ⟨.polynomial 56, [12, 58, 32], ⟨189, true, (381887/1000000)⟩⟩, ⟨.polynomial 74, [82, 35, 80, 10, 52], ⟨25, true, (50861/250000)⟩⟩]
def state65 : List Endpoint := [⟨25, true, (50861/250000)⟩, ⟨189, true, (381887/1000000)⟩, ⟨158, true, (447629/1000000)⟩, ⟨145, true, (392871/1000000)⟩, ⟨139, true, (7516/15625)⟩, ⟨135, true, (287007/500000)⟩, ⟨129, true, (385347/1000000)⟩, ⟨125, true, (254953/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 88, [29, 36, 41, 11, 58], ⟨18, true, (352989/1000000)⟩⟩, ⟨.polynomial 75, [34, 7, 84, 9, 51], ⟨29, true, (1827/10000)⟩⟩, ⟨.polynomial 4, [15, 70, 81, 73, 59], ⟨346, true, (22051/200000)⟩⟩, ⟨.polynomial 6, [32, 43, 44, 8, 61], ⟨138, true, (17539/62500)⟩⟩, ⟨.polynomial 77, [76, 0, 74, 9, 32], ⟨358, true, (1943/12500)⟩⟩, ⟨.polynomial 96, [18, 44, 43, 75, 33], ⟨48, true, (154409/1000000)⟩⟩, ⟨.polynomial 7, [77, 73, 76, 9, 33], ⟨148, true, (182291/1000000)⟩⟩, ⟨.polynomial 10, [36, 38, 17, 78, 54], ⟨14, true, (50139/125000)⟩⟩]
def state66 : List Endpoint := [⟨14, true, (50139/125000)⟩, ⟨148, true, (182291/1000000)⟩, ⟨48, true, (154409/1000000)⟩, ⟨358, true, (1943/12500)⟩, ⟨138, true, (17539/62500)⟩, ⟨346, true, (22051/200000)⟩, ⟨29, true, (1827/10000)⟩, ⟨18, true, (352989/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 78, [0, 72, 19, 73, 54], ⟨17, true, (8237/62500)⟩⟩, ⟨.polynomial 13, [18, 73, 16, 74, 55], ⟨127, true, (169901/1000000)⟩⟩, ⟨.polynomial 14, [81, 74, 15, 75, 56], ⟨137, true, (33919/200000)⟩⟩, ⟨.polynomial 79, [76, 13, 4, 75, 57], ⟨178, true, (10509/100000)⟩⟩, ⟨.polynomial 81, [10, 72, 89, 18, 64], ⟨279, true, (4929/40000)⟩⟩, ⟨.polynomial 91, [25, 75, 90, 50, 28], ⟨59, true, (67439/500000)⟩⟩, ⟨.polynomial 15, [22, 76, 1, 80, 57], ⟨259, true, (82461/500000)⟩⟩, ⟨.polynomial 60, [84, 78, 19, 81, 60], ⟨359, true, (126183/1000000)⟩⟩]
def state67 : List Endpoint := [⟨359, true, (126183/1000000)⟩, ⟨259, true, (82461/500000)⟩, ⟨59, true, (67439/500000)⟩, ⟨279, true, (4929/40000)⟩, ⟨178, true, (10509/100000)⟩, ⟨137, true, (33919/200000)⟩, ⟨127, true, (169901/1000000)⟩, ⟨17, true, (8237/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 61, [87, 94, 9, 95, 86, 46, 48], ⟨46, true, (108443/1000000)⟩⟩, ⟨.polynomial 92, [48, 58, 21, 11, 86, 16, 45], ⟨89, true, (13633/31250)⟩⟩, ⟨.polynomial 62, [47, 91, 22, 100, 28, 94, 73], ⟨126, true, (67469/500000)⟩⟩, ⟨.polynomial 93, [20, 98, 1, 87, 29, 61, 72], ⟨369, true, (156029/1000000)⟩⟩, ⟨.polynomial 63, [100, 13, 15, 12, 61, 23, 48], ⟨58, true, (92903/200000)⟩⟩, ⟨.polynomial 64, [83, 13, 98, 24, 7, 86, 66], ⟨57, true, (164791/1000000)⟩⟩, ⟨.polynomial 66, [35, 86, 94, 13, 102, 87, 43], ⟨45, true, (159621/500000)⟩⟩, ⟨.polynomial 29, [103, 83, 28, 100, 52, 85, 77], ⟨379, true, (218741/1000000)⟩⟩]
def state68 : List Endpoint := [⟨379, true, (218741/1000000)⟩, ⟨45, true, (159621/500000)⟩, ⟨57, true, (164791/1000000)⟩, ⟨58, true, (92903/200000)⟩, ⟨369, true, (156029/1000000)⟩, ⟨126, true, (67469/500000)⟩, ⟨89, true, (13633/31250)⟩, ⟨46, true, (108443/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨379, true, (218741/1000000)⟩, ⟨45, true, (159621/500000)⟩, ⟨57, true, (164791/1000000)⟩, ⟨58, true, (92903/200000)⟩, ⟨369, true, (156029/1000000)⟩, ⟨126, true, (67469/500000)⟩, ⟨46, true, (108443/1000000)⟩, ⟨359, true, (126183/1000000)⟩, ⟨259, true, (82461/500000)⟩, ⟨279, true, (4929/40000)⟩, ⟨178, true, (10509/100000)⟩, ⟨137, true, (33919/200000)⟩, ⟨127, true, (169901/1000000)⟩, ⟨17, true, (8237/62500)⟩, ⟨14, true, (50139/125000)⟩, ⟨148, true, (182291/1000000)⟩, ⟨358, true, (1943/12500)⟩, ⟨346, true, (22051/200000)⟩, ⟨29, true, (1827/10000)⟩, ⟨18, true, (352989/1000000)⟩, ⟨25, true, (50861/250000)⟩, ⟨158, true, (447629/1000000)⟩, ⟨145, true, (392871/1000000)⟩, ⟨249, true, (29293/62500)⟩, ⟨169, false, (498659/1000000)⟩, ⟨578, true, (124917/500000)⟩, ⟨357, true, (9733/31250)⟩, ⟨257, true, (123743/500000)⟩, ⟨169, true, (22251/62500)⟩, ⟨146, true, (3511/12500)⟩, ⟨134, false, (151891/250000)⟩, ⟨38, true, (156193/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 26, 27, 32, 42, 43, 46, 48, 49, 50, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 30, [21, 67, 19, 52, 3, 50, 44], ⟨789, true, (46259/250000)⟩⟩, ⟨.polynomial 31, [63, 51, 23, 1, 62, 53, 39], ⟨479, true, (82407/500000)⟩⟩, ⟨.polynomial 67, [73, 8, 67], ⟨24, true, (294443/1000000)⟩⟩, ⟨.polynomial 33, [72, 9, 20], ⟨34, true, (155849/500000)⟩⟩, ⟨.polynomial 35, [6, 17, 58], ⟨15, true, (389583/1000000)⟩⟩, ⟨.polynomial 36, [18, 72, 55], ⟨19, true, (9931/31250)⟩⟩, ⟨.polynomial 94, [71, 11, 35], ⟨124, true, (254409/500000)⟩⟩, ⟨.polynomial 38, [34, 19, 61], ⟨125, true, (510387/1000000)⟩⟩]
def state69 : List Endpoint := [⟨125, true, (510387/1000000)⟩, ⟨124, true, (254409/500000)⟩, ⟨19, true, (9931/31250)⟩, ⟨15, true, (389583/1000000)⟩, ⟨34, true, (155849/500000)⟩, ⟨24, true, (294443/1000000)⟩, ⟨479, true, (82407/500000)⟩, ⟨789, true, (46259/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 39, [20, 17, 58], ⟨129, true, (193063/500000)⟩⟩, ⟨.polynomial 95, [39, 43, 24], ⟨138, false, (674273/1000000)⟩⟩, ⟨.polynomial 69, [36, 21, 64], ⟨135, true, (574051/1000000)⟩⟩, ⟨.polynomial 40, [22, 11, 61], ⟨139, true, (60167/125000)⟩⟩, ⟨.polynomial 42, [67, 10, 62], ⟨149, true, (175407/500000)⟩⟩, ⟨.polynomial 43, [67, 38, 23], ⟨158, true, (111981/250000)⟩⟩, ⟨.polynomial 44, [24, 64, 13], ⟨189, true, (191563/500000)⟩⟩, ⟨.polynomial 45, [9, 39], ⟨16, true, (32577/200000)⟩⟩]
def state70 : List Endpoint := [⟨16, true, (32577/200000)⟩, ⟨189, true, (191563/500000)⟩, ⟨158, true, (111981/250000)⟩, ⟨149, true, (175407/500000)⟩, ⟨139, true, (60167/125000)⟩, ⟨135, true, (574051/1000000)⟩, ⟨138, false, (674273/1000000)⟩, ⟨129, true, (193063/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 84, [44, 58], ⟨69, true, (103409/500000)⟩⟩, ⟨.polynomial 46, [12], ⟨13, true, (389583/1000000)⟩⟩, ⟨.polynomial 47, [40], ⟨134, false, (607129/1000000)⟩⟩, ⟨.polynomial 70, [8], ⟨345, false, (425949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 84, 88, 91, 34, 13, 35], ⟨146, true, (281659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [68, 79, 5, 90, 17, 82], ⟨346, true, (22063/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [68, 54, 90, 91, 16, 10, 7], ⟨169, true, (178309/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [65, 73, 90, 36, 43, 15, 31], ⟨257, true, (248219/1000000)⟩⟩]
def state71 : List Endpoint := [⟨257, true, (248219/1000000)⟩, ⟨169, true, (178309/500000)⟩, ⟨346, true, (22063/200000)⟩, ⟨146, true, (281659/1000000)⟩, ⟨345, false, (425949/1000000)⟩, ⟨134, false, (607129/1000000)⟩, ⟨13, true, (389583/1000000)⟩, ⟨69, true, (103409/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [66, 74, 91, 37, 42, 15], ⟨279, true, (61697/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [67, 75, 92, 38, 95, 14, 32], ⟨357, true, (31157/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [68, 76, 93, 39, 8, 63], ⟨137, false, (306129/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [69, 77, 94, 40, 28, 49, 83], ⟨457, true, (25891/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [70, 78, 95, 41, 31, 14, 79], ⟨578, true, (31323/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [70, 87, 34, 95, 52, 88, 16], ⟨469, true, (56547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [70, 9, 35, 95, 69, 65], ⟨169, false, (498643/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [67, 85, 86, 3, 45, 26], ⟨17, true, (16489/125000)⟩⟩]
def state72 : List Endpoint := [⟨17, true, (16489/125000)⟩, ⟨169, false, (498643/1000000)⟩, ⟨469, true, (56547/200000)⟩, ⟨578, true, (31323/125000)⟩, ⟨457, true, (25891/125000)⟩, ⟨137, false, (306129/1000000)⟩, ⟨357, true, (31157/100000)⟩, ⟨279, true, (61697/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [68, 86, 87, 4, 25, 24], ⟨127, true, (34007/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [69, 87, 88, 5, 94, 22], ⟨137, true, (169601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [70, 88, 89, 6, 93, 41, 71], ⟨379, false, (200157/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [71, 89, 90, 7, 50, 21], ⟨178, true, (105139/1000000)⟩⟩, ⟨.polynomial 49, [105, 42, 14], ⟨34, true, (155879/500000)⟩⟩, ⟨.polynomial 86, [106, 20, 41], ⟨39, true, (455847/1000000)⟩⟩, ⟨.polynomial 71, [40, 6, 92], ⟨15, true, (389703/1000000)⟩⟩, ⟨.polynomial 0, [7, 106, 89], ⟨19, true, (39739/125000)⟩⟩]
def state73 : List Endpoint := [⟨19, true, (39739/125000)⟩, ⟨15, true, (389703/1000000)⟩, ⟨39, true, (455847/1000000)⟩, ⟨34, true, (155879/500000)⟩, ⟨178, true, (105139/1000000)⟩, ⟨379, false, (200157/500000)⟩, ⟨137, true, (169601/1000000)⟩, ⟨127, true, (34007/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨19, true, (39739/125000)⟩, ⟨15, true, (389703/1000000)⟩, ⟨39, true, (455847/1000000)⟩, ⟨34, true, (155879/500000)⟩, ⟨178, true, (105139/1000000)⟩, ⟨379, false, (200157/500000)⟩, ⟨137, true, (169601/1000000)⟩, ⟨127, true, (34007/200000)⟩, ⟨169, false, (498643/1000000)⟩, ⟨469, true, (56547/200000)⟩, ⟨578, true, (31323/125000)⟩, ⟨457, true, (25891/125000)⟩, ⟨137, false, (306129/1000000)⟩, ⟨357, true, (31157/100000)⟩, ⟨279, true, (61697/500000)⟩, ⟨257, true, (248219/1000000)⟩, ⟨169, true, (178309/500000)⟩, ⟨146, true, (281659/1000000)⟩, ⟨345, false, (425949/1000000)⟩, ⟨134, false, (607129/1000000)⟩, ⟨13, true, (389583/1000000)⟩, ⟨16, true, (32577/200000)⟩, ⟨149, true, (175407/500000)⟩, ⟨138, false, (674273/1000000)⟩, ⟨24, true, (294443/1000000)⟩, ⟨789, true, (46259/250000)⟩, ⟨379, true, (218741/1000000)⟩, ⟨58, true, (92903/200000)⟩, ⟨126, true, (67469/500000)⟩, ⟨359, true, (126183/1000000)⟩, ⟨14, true, (50139/125000)⟩, ⟨148, true, (182291/1000000)⟩, ⟨358, true, (1943/12500)⟩, ⟨38, true, (156193/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 27, 30, 37, 39, 40, 43, 45, 47, 54, 55, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 87, [67, 28, 17], ⟨124, true, (509597/1000000)⟩⟩, ⟨.polynomial 52, [68, 66, 10], ⟨249, true, (93747/200000)⟩⟩, ⟨.polynomial 53, [17, 9, 58], ⟨125, true, (255627/500000)⟩⟩, ⟨.polynomial 72, [10, 17, 55], ⟨129, true, (386429/1000000)⟩⟩, ⟨.polynomial 54, [17, 10, 60], ⟨135, true, (574171/1000000)⟩⟩, ⟨.polynomial 73, [11, 31, 57], ⟨139, true, (240671/500000)⟩⟩, ⟨.polynomial 1, [17, 63, 62], ⟨145, true, (49141/125000)⟩⟩, ⟨.polynomial 55, [63, 17, 11], ⟨158, true, (448723/1000000)⟩⟩]
def state74 : List Endpoint := [⟨158, true, (448723/1000000)⟩, ⟨145, true, (49141/125000)⟩, ⟨139, true, (240671/500000)⟩, ⟨135, true, (574171/1000000)⟩, ⟨129, true, (386429/1000000)⟩, ⟨125, true, (255627/500000)⟩, ⟨249, true, (93747/200000)⟩, ⟨124, true, (509597/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 56, [12, 60, 33], ⟨189, true, (15327/40000)⟩⟩, ⟨.polynomial 88, [29, 36, 42, 10, 59], ⟨18, true, (177291/500000)⟩⟩, ⟨.polynomial 75, [34, 6, 84, 8, 52], ⟨29, true, (91627/500000)⟩⟩, ⟨.polynomial 6, [31, 43, 44, 6, 61], ⟨138, true, (281037/1000000)⟩⟩, ⟨.polynomial 77, [76, 0, 74, 7, 31], ⟨358, true, (6227/40000)⟩⟩, ⟨.polynomial 96, [16, 44, 43, 75, 32], ⟨48, true, (155047/1000000)⟩⟩, ⟨.polynomial 7, [77, 73, 76, 7, 32], ⟨148, true, (91229/500000)⟩⟩, ⟨.polynomial 10, [35, 37, 15, 78, 54], ⟨14, true, (50247/125000)⟩⟩]
def state75 : List Endpoint := [⟨14, true, (50247/125000)⟩, ⟨148, true, (91229/500000)⟩, ⟨48, true, (155047/1000000)⟩, ⟨358, true, (6227/40000)⟩, ⟨138, true, (281037/1000000)⟩, ⟨29, true, (91627/500000)⟩, ⟨18, true, (177291/500000)⟩, ⟨189, true, (15327/40000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 78, [0, 72, 17, 73, 54], ⟨17, true, (132077/1000000)⟩⟩, ⟨.polynomial 13, [16, 73, 14, 74, 55], ⟨127, true, (17031/100000)⟩⟩, ⟨.polynomial 14, [81, 74, 13, 75, 56], ⟨137, true, (169621/1000000)⟩⟩, ⟨.polynomial 79, [76, 11, 4, 75, 57], ⟨178, true, (1053/10000)⟩⟩, ⟨.polynomial 81, [9, 72, 89, 16, 64], ⟨279, true, (6179/50000)⟩⟩, ⟨.polynomial 91, [23, 75, 90, 50, 26], ⟨59, true, (27043/200000)⟩⟩, ⟨.polynomial 60, [83, 77, 16, 80, 59], ⟨359, true, (126239/1000000)⟩⟩, ⟨.polynomial 61, [86, 93, 8, 94, 85, 44, 46], ⟨46, true, (108671/1000000)⟩⟩]
def state76 : List Endpoint := [⟨46, true, (108671/1000000)⟩, ⟨359, true, (126239/1000000)⟩, ⟨59, true, (27043/200000)⟩, ⟨279, true, (6179/50000)⟩, ⟨178, true, (1053/10000)⟩, ⟨137, true, (169621/1000000)⟩, ⟨127, true, (17031/100000)⟩, ⟨17, true, (132077/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 92, [46, 57, 18, 10, 85, 14, 43], ⟨89, true, (218941/500000)⟩⟩, ⟨.polynomial 62, [45, 90, 19, 98, 25, 93, 72], ⟨126, true, (1081/8000)⟩⟩, ⟨.polynomial 97, [10, 60, 11, 97, 12, 86, 71], ⟨346, true, (110349/1000000)⟩⟩, ⟨.polynomial 98, [28, 61, 19, 98, 54, 87, 72], ⟨356, true, (22519/125000)⟩⟩, ⟨.polynomial 93, [19, 99, 3, 88, 28, 62, 73], ⟨369, true, (156461/1000000)⟩⟩, ⟨.polynomial 63, [101, 14, 16, 13, 62, 22, 48], ⟨58, true, (465503/1000000)⟩⟩, ⟨.polynomial 64, [84, 14, 99, 23, 8, 87, 67], ⟨57, true, (3301/20000)⟩⟩, ⟨.polynomial 66, [34, 87, 95, 14, 103, 88, 43], ⟨45, true, (31973/100000)⟩⟩]
def state77 : List Endpoint := [⟨45, true, (31973/100000)⟩, ⟨57, true, (3301/20000)⟩, ⟨58, true, (465503/1000000)⟩, ⟨369, true, (156461/1000000)⟩, ⟨356, true, (22519/125000)⟩, ⟨346, true, (110349/1000000)⟩, ⟨126, true, (1081/8000)⟩, ⟨89, true, (218941/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨45, true, (31973/100000)⟩, ⟨57, true, (3301/20000)⟩, ⟨58, true, (465503/1000000)⟩, ⟨369, true, (156461/1000000)⟩, ⟨356, true, (22519/125000)⟩, ⟨346, true, (110349/1000000)⟩, ⟨126, true, (1081/8000)⟩, ⟨46, true, (108671/1000000)⟩, ⟨359, true, (126239/1000000)⟩, ⟨279, true, (6179/50000)⟩, ⟨178, true, (1053/10000)⟩, ⟨137, true, (169621/1000000)⟩, ⟨127, true, (17031/100000)⟩, ⟨17, true, (132077/1000000)⟩, ⟨14, true, (50247/125000)⟩, ⟨148, true, (91229/500000)⟩, ⟨358, true, (6227/40000)⟩, ⟨29, true, (91627/500000)⟩, ⟨145, true, (49141/125000)⟩, ⟨135, true, (574171/1000000)⟩, ⟨249, true, (93747/200000)⟩, ⟨169, false, (498643/1000000)⟩, ⟨578, true, (31323/125000)⟩, ⟨357, true, (31157/100000)⟩, ⟨257, true, (248219/1000000)⟩, ⟨169, true, (178309/500000)⟩, ⟨146, true, (281659/1000000)⟩, ⟨134, false, (607129/1000000)⟩, ⟨13, true, (389583/1000000)⟩, ⟨38, true, (156193/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨348, false, (249/1000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 21, 25, 27, 30, 40, 42, 45, 47, 48, 49, 51, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 29, [67, 47, 19, 64, 28, 49, 41], ⟨379, true, (2189/10000)⟩⟩, ⟨.polynomial 31, [60, 48, 19, 0, 59, 50, 37], ⟨479, true, (164953/1000000)⟩⟩, ⟨.polynomial 67, [70, 9, 64], ⟨24, true, (294671/1000000)⟩⟩, ⟨.polynomial 33, [69, 10, 8], ⟨34, true, (15601/50000)⟩⟩, ⟨.polynomial 35, [5, 17, 55], ⟨15, true, (390127/1000000)⟩⟩, ⟨.polynomial 36, [18, 69, 52], ⟨19, true, (318077/1000000)⟩⟩, ⟨.polynomial 94, [68, 12, 32], ⟨124, true, (63723/125000)⟩⟩, ⟨.polynomial 38, [31, 19, 58], ⟨125, true, (511529/1000000)⟩⟩]
def state78 : List Endpoint := [⟨125, true, (511529/1000000)⟩, ⟨124, true, (63723/125000)⟩, ⟨19, true, (318077/1000000)⟩, ⟨15, true, (390127/1000000)⟩, ⟨34, true, (15601/50000)⟩, ⟨24, true, (294671/1000000)⟩, ⟨479, true, (164953/1000000)⟩, ⟨379, true, (2189/10000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 39, [20, 17, 55], ⟨129, true, (38689/100000)⟩⟩, ⟨.polynomial 95, [36, 41, 24], ⟨138, false, (673671/1000000)⟩⟩, ⟨.polynomial 69, [33, 21, 61], ⟨135, true, (574191/1000000)⟩⟩, ⟨.polynomial 42, [63, 9, 58], ⟨149, true, (350953/1000000)⟩⟩, ⟨.polynomial 43, [63, 34, 22], ⟨158, true, (112221/250000)⟩⟩, ⟨.polynomial 45, [7, 34], ⟨16, true, (40759/250000)⟩⟩, ⟨.polynomial 84, [39, 54], ⟨69, true, (3237/15625)⟩⟩, ⟨.polynomial 46, [10], ⟨13, true, (390127/1000000)⟩⟩]
def state79 : List Endpoint := [⟨13, true, (390127/1000000)⟩, ⟨69, true, (3237/15625)⟩, ⟨16, true, (40759/250000)⟩, ⟨158, true, (112221/250000)⟩, ⟨149, true, (350953/1000000)⟩, ⟨135, true, (574191/1000000)⟩, ⟨138, false, (673671/1000000)⟩, ⟨129, true, (38689/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 47, [34], ⟨134, false, (75859/125000)⟩⟩, ⟨.polynomial 70, [6], ⟨345, false, (425809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 79, 83, 86, 32, 11, 33], ⟨146, true, (282099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 74, 5, 85, 15, 77], ⟨346, true, (55181/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [60, 67, 84, 33, 88, 26, 80], ⟨267, true, (51069/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [61, 68, 85, 34, 38, 12], ⟨279, true, (773/6250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [62, 69, 86, 35, 89, 11, 30], ⟨357, true, (19477/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [63, 70, 87, 36, 7, 58], ⟨137, false, (306011/1000000)⟩⟩]
def state80 : List Endpoint := [⟨137, false, (306011/1000000)⟩, ⟨357, true, (19477/62500)⟩, ⟨279, true, (773/6250)⟩, ⟨267, true, (51069/500000)⟩, ⟨346, true, (55181/500000)⟩, ⟨146, true, (282099/1000000)⟩, ⟨345, false, (425809/1000000)⟩, ⟨134, false, (75859/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [64, 71, 88, 37, 24, 42, 77], ⟨457, true, (20729/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [65, 72, 89, 38, 27, 12, 73], ⟨578, true, (251007/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 81, 32, 89, 46, 82, 14], ⟨469, true, (141381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 8, 33, 89, 64, 60], ⟨169, false, (498633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [62, 79, 80, 3, 42, 23], ⟨17, true, (132147/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [63, 80, 81, 4, 22, 21], ⟨127, true, (170387/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [64, 81, 82, 5, 88, 19], ⟨137, true, (21203/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [65, 82, 83, 6, 11, 35, 86], ⟨367, true, (27609/250000)⟩⟩]
def state81 : List Endpoint := [⟨367, true, (27609/250000)⟩, ⟨137, true, (21203/125000)⟩, ⟨127, true, (170387/1000000)⟩, ⟨17, true, (132147/1000000)⟩, ⟨169, false, (498633/1000000)⟩, ⟨469, true, (141381/500000)⟩, ⟨578, true, (251007/1000000)⟩, ⟨457, true, (20729/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨367, true, (27609/250000)⟩, ⟨137, true, (21203/125000)⟩, ⟨127, true, (170387/1000000)⟩, ⟨17, true, (132147/1000000)⟩, ⟨169, false, (498633/1000000)⟩, ⟨469, true, (141381/500000)⟩, ⟨578, true, (251007/1000000)⟩, ⟨457, true, (20729/100000)⟩, ⟨137, false, (306011/1000000)⟩, ⟨357, true, (19477/62500)⟩, ⟨279, true, (773/6250)⟩, ⟨267, true, (51069/500000)⟩, ⟨346, true, (55181/500000)⟩, ⟨345, false, (425809/1000000)⟩, ⟨134, false, (75859/125000)⟩, ⟨13, true, (390127/1000000)⟩, ⟨69, true, (3237/15625)⟩, ⟨16, true, (40759/250000)⟩, ⟨158, true, (112221/250000)⟩, ⟨149, true, (350953/1000000)⟩, ⟨138, false, (673671/1000000)⟩, ⟨24, true, (294671/1000000)⟩, ⟨379, true, (2189/10000)⟩, ⟨57, true, (3301/20000)⟩, ⟨58, true, (465503/1000000)⟩, ⟨369, true, (156461/1000000)⟩, ⟨46, true, (108671/1000000)⟩, ⟨359, true, (126239/1000000)⟩, ⟨14, true, (50247/125000)⟩, ⟨148, true, (91229/500000)⟩, ⟨358, true, (6227/40000)⟩, ⟨38, true, (156193/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 29, 31, 33, 34, 35, 39, 40, 46, 47, 48, 61, 62, 63, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [35, 48, 49, 7, 53, 27, 36], ⟨379, false, (80061/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [36, 49, 50, 8, 30, 19], ⟨178, true, (105327/1000000)⟩⟩, ⟨.polynomial 49, [64, 28, 14], ⟨34, true, (312033/1000000)⟩⟩, ⟨.polynomial 86, [65, 19, 28], ⟨39, true, (456629/1000000)⟩⟩, ⟨.polynomial 71, [27, 7, 52], ⟨15, true, (390197/1000000)⟩⟩, ⟨.polynomial 0, [8, 65, 50], ⟨19, true, (318147/1000000)⟩⟩, ⟨.polynomial 99, [65, 17, 6], ⟨237, true, (152787/500000)⟩⟩, ⟨.polynomial 52, [65, 64, 12], ⟨249, true, (234381/500000)⟩⟩]
def state82 : List Endpoint := [⟨249, true, (234381/500000)⟩, ⟨237, true, (152787/500000)⟩, ⟨19, true, (318147/1000000)⟩, ⟨15, true, (390197/1000000)⟩, ⟨39, true, (456629/1000000)⟩, ⟨34, true, (312033/1000000)⟩, ⟨178, true, (105327/1000000)⟩, ⟨379, false, (80061/200000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 72, [10, 18, 53], ⟨129, true, (387067/1000000)⟩⟩, ⟨.polynomial 54, [18, 10, 57], ⟨135, true, (35891/62500)⟩⟩, ⟨.polynomial 73, [11, 32, 55], ⟨139, true, (120381/250000)⟩⟩, ⟨.polynomial 1, [18, 60, 59], ⟨145, true, (39329/100000)⟩⟩, ⟨.polynomial 55, [60, 18, 10], ⟨158, true, (224667/500000)⟩⟩, ⟨.polynomial 88, [28, 37, 44, 8, 57], ⟨18, true, (35551/100000)⟩⟩, ⟨.polynomial 75, [35, 5, 79, 6, 52], ⟨29, true, (183579/1000000)⟩⟩, ⟨.polynomial 6, [30, 45, 46, 5, 59], ⟨138, true, (140637/500000)⟩⟩]
def state83 : List Endpoint := [⟨138, true, (140637/500000)⟩, ⟨29, true, (183579/1000000)⟩, ⟨18, true, (35551/100000)⟩, ⟨158, true, (224667/500000)⟩, ⟨145, true, (39329/100000)⟩, ⟨139, true, (120381/250000)⟩, ⟨135, true, (35891/62500)⟩, ⟨129, true, (387067/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 77, [72, 0, 70, 6, 30], ⟨358, true, (155811/1000000)⟩⟩, ⟨.polynomial 96, [14, 46, 45, 71, 31], ⟨48, true, (77707/500000)⟩⟩, ⟨.polynomial 7, [73, 69, 72, 6, 31], ⟨148, true, (91277/500000)⟩⟩, ⟨.polynomial 10, [34, 38, 13, 74, 55], ⟨14, true, (201241/500000)⟩⟩, ⟨.polynomial 78, [0, 68, 15, 69, 55], ⟨17, true, (132243/1000000)⟩⟩, ⟨.polynomial 14, [76, 69, 11, 70, 56], ⟨137, true, (33927/200000)⟩⟩, ⟨.polynomial 79, [71, 9, 3, 70, 57], ⟨178, true, (52709/500000)⟩⟩, ⟨.polynomial 81, [8, 68, 83, 14, 62], ⟨279, true, (30947/250000)⟩⟩]
def state84 : List Endpoint := [⟨279, true, (30947/250000)⟩, ⟨178, true, (52709/500000)⟩, ⟨137, true, (33927/200000)⟩, ⟨17, true, (132243/1000000)⟩, ⟨14, true, (201241/500000)⟩, ⟨148, true, (91277/500000)⟩, ⟨48, true, (77707/500000)⟩, ⟨358, true, (155811/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨279, true, (30947/250000)⟩, ⟨178, true, (52709/500000)⟩, ⟨137, true, (33927/200000)⟩, ⟨17, true, (132243/1000000)⟩, ⟨14, true, (201241/500000)⟩, ⟨148, true, (91277/500000)⟩, ⟨48, true, (77707/500000)⟩, ⟨358, true, (155811/1000000)⟩, ⟨18, true, (35551/100000)⟩, ⟨158, true, (224667/500000)⟩, ⟨145, true, (39329/100000)⟩, ⟨139, true, (120381/250000)⟩, ⟨135, true, (35891/62500)⟩, ⟨249, true, (234381/500000)⟩, ⟨237, true, (152787/500000)⟩, ⟨19, true, (318147/1000000)⟩, ⟨39, true, (456629/1000000)⟩, ⟨34, true, (312033/1000000)⟩, ⟨379, false, (80061/200000)⟩, ⟨169, false, (498633/1000000)⟩, ⟨137, false, (306011/1000000)⟩, ⟨134, false, (75859/125000)⟩, ⟨13, true, (390127/1000000)⟩, ⟨16, true, (40759/250000)⟩, ⟨138, false, (673671/1000000)⟩, ⟨359, true, (126239/1000000)⟩, ⟨38, true, (156193/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨479, false, (16689/50000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 28, 32, 38, 39, 41, 44, 51, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 91, [16, 38, 49, 25, 18], ⟨59, true, (135413/1000000)⟩⟩, ⟨.polynomial 15, [14, 39, 1, 43, 29], ⟨259, true, (1651/10000)⟩⟩, ⟨.polynomial 61, [47, 52, 7, 53, 46, 25, 26], ⟨46, true, (54401/500000)⟩⟩, ⟨.polynomial 62, [25, 50, 14, 56, 18, 51, 37], ⟨126, true, (67617/500000)⟩⟩, ⟨.polynomial 63, [56, 9, 11, 8, 30, 14, 25], ⟨58, true, (58261/125000)⟩⟩, ⟨.polynomial 64, [43, 9, 54, 15, 4, 46, 34], ⟨57, true, (165203/1000000)⟩⟩, ⟨.polynomial 66, [23, 46, 52, 9, 58, 47, 26], ⟨45, true, (20001/62500)⟩⟩, ⟨.polynomial 29, [59, 44, 19, 56, 29, 45, 40], ⟨379, true, (13687/62500)⟩⟩]
def state85 : List Endpoint := [⟨379, true, (13687/62500)⟩, ⟨45, true, (20001/62500)⟩, ⟨57, true, (165203/1000000)⟩, ⟨58, true, (58261/125000)⟩, ⟨126, true, (67617/500000)⟩, ⟨46, true, (54401/500000)⟩, ⟨259, true, (1651/10000)⟩, ⟨59, true, (135413/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 30, [17, 57, 16, 46, 3, 45, 41], ⟨789, true, (46471/250000)⟩⟩, ⟨.polynomial 31, [55, 46, 19, 1, 54, 47, 40], ⟨479, true, (165037/1000000)⟩⟩, ⟨.polynomial 35, [4, 13, 50], ⟨15, true, (195223/500000)⟩⟩, ⟨.polynomial 36, [14, 60, 48], ⟨19, true, (318243/1000000)⟩⟩, ⟨.polynomial 68, [60, 8, 55], ⟨123, true, (160617/500000)⟩⟩, ⟨.polynomial 40, [15, 5, 50], ⟨139, true, (481627/1000000)⟩⟩, ⟨.polynomial 42, [55, 4, 51], ⟨149, true, (351037/1000000)⟩⟩, ⟨.polynomial 44, [16, 52, 6], ⟨189, true, (192151/500000)⟩⟩]
def state86 : List Endpoint := [⟨189, true, (192151/500000)⟩, ⟨149, true, (351037/1000000)⟩, ⟨139, true, (481627/1000000)⟩, ⟨123, true, (160617/500000)⟩, ⟨19, true, (318243/1000000)⟩, ⟨15, true, (195223/500000)⟩, ⟨479, true, (165037/1000000)⟩, ⟨789, true, (46471/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 45, [4, 35], ⟨16, true, (40781/250000)⟩⟩, ⟨.polynomial 46, [6], ⟨13, true, (195223/500000)⟩⟩, ⟨.polynomial 47, [28], ⟨134, false, (60671/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [55, 62, 2, 70, 25, 63, 24], ⟨468, true, (57613/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [55, 47, 70, 71, 8, 6, 4], ⟨169, true, (71433/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [56, 48, 71, 72, 70, 13, 12], ⟨679, true, (13013/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [54, 59, 71, 25, 75, 18, 69], ⟨267, true, (102161/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [55, 60, 72, 26, 16, 33, 65], ⟨457, true, (207387/1000000)⟩⟩]
def state87 : List Endpoint := [⟨457, true, (207387/1000000)⟩, ⟨267, true, (102161/1000000)⟩, ⟨679, true, (13013/100000)⟩, ⟨169, true, (71433/200000)⟩, ⟨468, true, (57613/500000)⟩, ⟨134, false, (60671/100000)⟩, ⟨13, true, (195223/500000)⟩, ⟨16, true, (40781/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨457, true, (207387/1000000)⟩, ⟨267, true, (102161/1000000)⟩, ⟨679, true, (13013/100000)⟩, ⟨169, true, (71433/200000)⟩, ⟨468, true, (57613/500000)⟩, ⟨134, false, (60671/100000)⟩, ⟨13, true, (195223/500000)⟩, ⟨16, true, (40781/250000)⟩, ⟨149, true, (351037/1000000)⟩, ⟨139, true, (481627/1000000)⟩, ⟨123, true, (160617/500000)⟩, ⟨19, true, (318243/1000000)⟩, ⟨15, true, (195223/500000)⟩, ⟨379, true, (13687/62500)⟩, ⟨46, true, (54401/500000)⟩, ⟨259, true, (1651/10000)⟩, ⟨14, true, (201241/500000)⟩, ⟨148, true, (91277/500000)⟩, ⟨237, true, (152787/500000)⟩, ⟨38, true, (156193/500000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 21, 22, 28, 29, 38, 50, 54, 62, 63, 64, 65, 67, 68, 72, 73, 74, 75, 78, 79] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [20, 23, 24, 0, 16, 12], ⟨17, true, (26457/200000)⟩⟩]
def state88 : List Endpoint := [⟨17, true, (26457/200000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-156193/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-195223/500000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-318243/1000000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-160617/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-1651/10000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((60671/100000),[])]
def factor9 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-481627/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-91277/500000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-351037/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-57613/500000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-71433/200000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-40781/250000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-152787/500000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-26457/200000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-13687/62500),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-102161/1000000),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-13013/100000),[])]
def factor24 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-54401/500000),[])]
def factor27 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation37
def factor37 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨38, true, (156193/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((156193/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (195223/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((195223/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (318243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((318243/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (160617/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((160617/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (1651/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((1651/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (60671/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((60671/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (481627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((481627/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (91277/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((91277/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (351037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((351037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (57613/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((57613/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (71433/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((71433/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (40781/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((40781/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (152787/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((152787/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (26457/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((26457/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (13687/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((13687/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (102161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((102161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (13013/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((13013/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (54401/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((54401/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((292263/1000000),(63899/200000)), ((77651/500000),(113649/500000)), ((718369/1000000),(770627/1000000)), ((64659/125000),(296253/500000)), ((718369/1000000),(770627/1000000)), ((136101/200000),(364567/500000)), ((134203/500000),(279209/500000)), ((146347/1000000),(297359/1000000)), ((202177/1000000),(41849/125000)), ((41617/62500),(7819/10000)), ((232001/250000),1), ((116219/500000),(262287/1000000)), ((85457/200000),(479543/1000000)), ((474677/500000),1)]

def box0 : Box := [((127599/1000000),(63899/200000)), ((24973/200000),(505871/1000000)), ((532927/1000000),(426847/500000)), ((212531/500000),(763221/1000000)), ((532911/1000000),(426847/500000)), ((136101/200000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((366321/500000),1), ((187053/1000000),(564127/1000000)), ((85457/200000),(31657/55000)), ((382767/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127599/1000000)⟩, ⟨1,1,true,(24973/200000)⟩, ⟨2,11,true,(187053/1000000)⟩, ⟨3,0,false,(415041/1000000)⟩, ⟨3,5,true,(584959/1000000)⟩, ⟨4,0,false,(63899/200000)⟩, ⟨4,5,true,(136101/200000)⟩, ⟨4,12,true,(85457/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127599/1000000),(63899/200000)), ((24973/200000),(121369/250000)), ((532927/1000000),(838589/1000000)), ((212531/500000),(296253/500000)), ((118477/200000),(426847/500000)), ((136101/200000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((3077/4000),1), ((187053/1000000),(237269/500000)), ((85457/200000),(31657/55000)), ((787757/1000000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(121369/250000)⟩, ⟨6,4,true,(118477/200000)⟩, ⟨7,2,false,(838589/1000000)⟩, ⟨7,10,true,(3077/4000)⟩, ⟨7,11,false,(564109/1000000)⟩, ⟨8,3,false,(296253/500000)⟩, ⟨9,13,true,(787757/1000000)⟩, ⟨10,11,false,(237269/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127599/1000000),(63899/200000)), ((24973/200000),(121369/250000)), ((532927/1000000),(838589/1000000)), ((212531/500000),(296253/500000)), ((718369/1000000),(426847/500000)), ((136101/200000),(7819/10000)), ((235959/1000000),(62239/100000)), ((65151/500000),(399113/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((3077/4000),1), ((187053/1000000),(88339/200000)), ((85457/200000),(56261/100000)), ((474677/500000),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(884513/1000000)⟩, ⟨12,4,true,(718369/1000000)⟩, ⟨12,5,false,(7819/10000)⟩, ⟨12,12,false,(56261/100000)⟩, ⟨12,13,true,(474677/500000)⟩, ⟨13,7,true,(65151/500000)⟩, ⟨14,11,false,(88339/200000)⟩, ⟨15,7,false,(399113/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127599/1000000),(63899/200000)), ((24973/200000),(473519/1000000)), ((532927/1000000),(838589/1000000)), ((212531/500000),(296253/500000)), ((718369/1000000),(426847/500000)), ((136101/200000),(7819/10000)), ((134203/500000),(579899/1000000)), ((65151/500000),(399113/1000000)), ((202177/1000000),(210679/500000)), ((57877/100000),(7819/10000)), ((3077/4000),1), ((187053/1000000),(88339/200000)), ((85457/200000),(56261/100000)), ((474677/500000),1)]
def cutGroup3 : List Cut := [⟨16,6,true,(24931/100000)⟩, ⟨17,6,false,(579899/1000000)⟩, ⟨18,1,false,(473519/1000000)⟩, ⟨19,9,false,(7819/10000)⟩, ⟨20,8,true,(202177/1000000)⟩, ⟨21,8,false,(459869/1000000)⟩, ⟨22,6,true,(134203/500000)⟩, ⟨23,8,false,(210679/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((65151/500000),(63899/200000)), ((24973/200000),(473519/1000000)), ((718369/1000000),(838589/1000000)), ((212531/500000),(296253/500000)), ((718369/1000000),(838589/1000000)), ((136101/200000),(7819/10000)), ((134203/500000),(579899/1000000)), ((146347/1000000),(297359/1000000)), ((202177/1000000),(41849/125000)), ((41617/62500),(7819/10000)), ((3077/4000),1), ((187053/1000000),(88339/200000)), ((85457/200000),(56261/100000)), ((474677/500000),1)]
def cutGroup4 : List Cut := [⟨24,9,true,(41617/62500)⟩, ⟨25,7,true,(146347/1000000)⟩, ⟨26,7,false,(92253/250000)⟩, ⟨27,7,false,(297359/1000000)⟩, ⟨28,8,false,(41849/125000)⟩, ⟨29,2,true,(718369/1000000)⟩, ⟨29,4,false,(838589/1000000)⟩, ⟨30,0,true,(65151/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((65151/500000),(63899/200000)), ((77651/500000),(473519/1000000)), ((718369/1000000),(770627/1000000)), ((64659/125000),(296253/500000)), ((718369/1000000),(770627/1000000)), ((136101/200000),(364567/500000)), ((134203/500000),(279209/500000)), ((146347/1000000),(297359/1000000)), ((202177/1000000),(41849/125000)), ((41617/62500),(7819/10000)), ((3077/4000),1), ((187053/1000000),(262287/1000000)), ((85457/200000),(479543/1000000)), ((474677/500000),1)]
def cutGroup5 : List Cut := [⟨31,2,false,(770627/1000000)⟩, ⟨31,3,true,(64659/125000)⟩, ⟨31,11,false,(262287/1000000)⟩, ⟨32,4,false,(770627/1000000)⟩, ⟨33,5,false,(364567/500000)⟩, ⟨33,12,false,(479543/1000000)⟩, ⟨34,1,true,(77651/500000)⟩, ⟨35,6,false,(279209/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨36,1,false,(372159/1000000)⟩, ⟨37,0,true,(292263/1000000)⟩, ⟨37,1,false,(113649/500000)⟩, ⟨37,10,true,(232001/250000)⟩, ⟨37,11,true,(116219/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor38.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor38 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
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
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  exact coordinate_false p hbox hs hstate88


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmpmp
