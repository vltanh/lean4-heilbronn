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

/-! The scalar contradiction of the BC/SH route Rmmppmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmmpp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb20 := (Bracket.fact (2,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨249, false, (218787/250000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,9) false (15350505783/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 7 9 false
              [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12])] ((15350505783/50000000000))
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
    cap_seed hs (3,5,1) true (426847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((426847/500000))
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
    cap_seed hs (2,4,9) true (218787/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((218787/250000))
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
    cap_seed hs (2,3,4) true (278133760041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((278133760041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (54527156287/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((54527156287/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (271496910417/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((271496910417/500000000000))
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
    cap_seed hs (0,5,8) false (218108217089/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((218108217089/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (208822976139/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((208822976139/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (158913/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((158913/250000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (140908261143/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-140908261143/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(-1,[136, 389]), (1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (1,[126, 369]), (-1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [[(-1,[37, 679]), (1,[67, 379]), (-1,[79, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(1,[67, 789]), (-1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(-1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(1,[357]), (-1,[379]), (-1,[359]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    signed_clause hs C68.terms (by
      have h := p.upper_area.1
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 64, 52], ⟨369, false, (446217/1000000)⟩⟩, ⟨.polynomial 1, [64, 53, 63, 54, 12], ⟨36, true, (2593/25000)⟩⟩, ⟨.polynomial 2, [69, 35, 64, 49, 10], ⟨38, true, (5021/50000)⟩⟩, ⟨.polynomial 3, [0, 42, 65, 43, 23], ⟨389, true, (61029/500000)⟩⟩, ⟨.polynomial 4, [2, 40, 66, 41, 22], ⟨369, true, (36753/250000)⟩⟩, ⟨.polynomial 5, [54, 45, 52, 46, 15], ⟨138, true, (120633/1000000)⟩⟩, ⟨.polynomial 6, [71, 38, 64, 47, 10], ⟨14, true, (235813/1000000)⟩⟩, ⟨.polynomial 7, [48, 34, 45, 36, 9], ⟨137, true, (81369/500000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (81369/500000)⟩, ⟨14, true, (235813/1000000)⟩, ⟨138, true, (120633/1000000)⟩, ⟨369, true, (36753/250000)⟩, ⟨389, true, (61029/500000)⟩, ⟨38, true, (5021/50000)⟩, ⟨36, true, (2593/25000)⟩, ⟨369, false, (446217/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 31, 45, 36, 11], ⟨146, true, (216549/1000000)⟩⟩, ⟨.polynomial 9, [7, 32, 61, 46, 8], ⟨16, true, (123/1000)⟩⟩, ⟨.polynomial 10, [69, 34, 60, 41, 24], ⟨489, true, (2593/25000)⟩⟩, ⟨.polynomial 11, [73, 41, 67, 50, 26], ⟨359, true, (38541/250000)⟩⟩, ⟨.polynomial 12, [74, 33, 63, 7, 24], ⟨379, true, (72021/500000)⟩⟩, ⟨.polynomial 13, [65, 9, 63, 8, 30], ⟨689, true, (166313/1000000)⟩⟩, ⟨.polynomial 14, [70, 3, 64, 44, 29], ⟨589, true, (13989/125000)⟩⟩, ⟨.polynomial 15, [66, 1, 65, 36, 27], ⟨789, true, (36837/250000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (36837/250000)⟩, ⟨589, true, (13989/125000)⟩, ⟨689, true, (166313/1000000)⟩, ⟨379, true, (72021/500000)⟩, ⟨359, true, (38541/250000)⟩, ⟨489, true, (2593/25000)⟩, ⟨16, true, (123/1000)⟩, ⟨146, true, (216549/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [57, 69, 7, 13, 53, 75, 29], ⟨346, true, (14911/125000)⟩⟩, ⟨.polynomial 17, [59, 71, 49, 79, 58, 73, 21], ⟨49, true, (19369/50000)⟩⟩, ⟨.polynomial 18, [78, 12, 71, 59, 77, 55, 36], ⟨468, true, (15397/125000)⟩⟩, ⟨.polynomial 19, [51, 6, 46, 58, 48, 7, 22], ⟨457, true, (2201/20000)⟩⟩, ⟨.polynomial 20, [41, 13, 71, 11, 72, 49, 21], ⟨67, true, (16219/125000)⟩⟩, ⟨.polynomial 21, [18, 44, 17, 11, 71, 58, 38], ⟨168, true, (131471/1000000)⟩⟩, ⟨.polynomial 22, [81, 44, 11, 77, 72, 51, 37], ⟨178, true, (2997/25000)⟩⟩, ⟨.polynomial 23, [20, 44, 19, 2, 73, 58, 40], ⟨678, true, (109651/1000000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (109651/1000000)⟩, ⟨178, true, (2997/25000)⟩, ⟨168, true, (131471/1000000)⟩, ⟨67, true, (16219/125000)⟩, ⟨457, true, (2201/20000)⟩, ⟨468, true, (15397/125000)⟩, ⟨49, true, (19369/50000)⟩, ⟨346, true, (14911/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 46, 56, 11, 65, 49, 28], ⟨479, true, (13903/125000)⟩⟩, ⟨.polynomial 25, [23, 85, 8], ⟨34, true, (39501/125000)⟩⟩, ⟨.polynomial 26, [24, 16, 63], ⟨13, true, (7993/25000)⟩⟩, ⟨.polynomial 27, [25, 6, 62], ⟨37, true, (40809/125000)⟩⟩, ⟨.polynomial 28, [88, 81, 9], ⟨48, true, (38647/125000)⟩⟩, ⟨.polynomial 29, [19, 82, 7], ⟨18, true, (347471/1000000)⟩⟩, ⟨.polynomial 30, [9, 83, 6], ⟨78, true, (332403/1000000)⟩⟩, ⟨.polynomial 31, [10, 82, 52], ⟨69, true, (39469/125000)⟩⟩]
def state3 : List Endpoint := [⟨69, true, (39469/125000)⟩, ⟨78, true, (332403/1000000)⟩, ⟨18, true, (347471/1000000)⟩, ⟨48, true, (38647/125000)⟩, ⟨37, true, (40809/125000)⟩, ⟨13, true, (7993/25000)⟩, ⟨34, true, (39501/125000)⟩, ⟨479, true, (13903/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [24, 19, 54], ⟨139, true, (19989/50000)⟩⟩, ⟨.polynomial 33, [13, 62, 60], ⟨145, true, (5921/20000)⟩⟩, ⟨.polynomial 34, [63, 9, 56], ⟨149, true, (37153/125000)⟩⟩, ⟨.polynomial 35, [12, 57, 19], ⟨189, true, (90057/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [56, 19, 96, 34, 91, 28, 65], ⟨167, true, (10203/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [55, 74, 27, 35, 99, 4], ⟨369, true, (83357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 75, 28, 36, 99, 80, 4], ⟨456, true, (190551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 76, 29, 37, 21, 78, 4], ⟨469, true, (264133/1000000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (264133/1000000)⟩, ⟨456, true, (190551/1000000)⟩, ⟨369, true, (83357/500000)⟩, ⟨167, true, (10203/100000)⟩, ⟨189, true, (90057/250000)⟩, ⟨149, true, (37153/125000)⟩, ⟨145, true, (5921/20000)⟩, ⟨139, true, (19989/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [58, 77, 30, 38, 9, 74, 17], ⟨678, true, (132399/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [59, 78, 31, 39, 91, 37, 5], ⟨689, true, (122279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [59, 4, 10, 40, 13, 82, 31], ⟨468, true, (27681/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [60, 30, 94, 15, 40, 54], ⟨78, false, (38017/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [56, 65, 95, 23, 106, 6], ⟨379, true, (18427/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [57, 66, 96, 24, 16, 2, 34], ⟨478, true, (144849/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [58, 67, 97, 25, 28, 6], ⟨479, true, (55793/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 6, 100, 26, 114, 95, 94], ⟨236, true, (121437/1000000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (121437/1000000)⟩, ⟨479, true, (55793/500000)⟩, ⟨478, true, (144849/1000000)⟩, ⟨379, true, (18427/125000)⟩, ⟨78, false, (38017/62500)⟩, ⟨468, true, (27681/200000)⟩, ⟨689, true, (122279/500000)⟩, ⟨678, true, (132399/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨236, true, (121437/1000000)⟩, ⟨479, true, (55793/500000)⟩, ⟨478, true, (144849/1000000)⟩, ⟨379, true, (18427/125000)⟩, ⟨468, true, (27681/200000)⟩, ⟨689, true, (122279/500000)⟩, ⟨469, true, (264133/1000000)⟩, ⟨456, true, (190551/1000000)⟩, ⟨369, true, (83357/500000)⟩, ⟨167, true, (10203/100000)⟩, ⟨145, true, (5921/20000)⟩, ⟨69, true, (39469/125000)⟩, ⟨18, true, (347471/1000000)⟩, ⟨13, true, (7993/25000)⟩, ⟨34, true, (39501/125000)⟩, ⟨168, true, (131471/1000000)⟩, ⟨346, true, (14911/125000)⟩, ⟨589, true, (13989/125000)⟩, ⟨146, true, (216549/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨389, true, (61029/500000)⟩, ⟨38, true, (5021/50000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨249, false, (218787/250000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 14, 16, 18, 21, 22, 26, 31, 33, 39, 40, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 77, 78, 79, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 101, 102, 104, 105, 106, 108, 109, 110, 114, 115] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [32, 5, 11, 62, 21, 69], ⟨36, true, (110323/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [33, 6, 12, 63, 13, 64], ⟨16, true, (13567/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [34, 7, 13, 64, 34], ⟨69, false, (534877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,9, true⟩, [35, 8, 14, 65, 40, 23], ⟨369, false, (97673/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [33, 22, 61, 62, 31, 27], ⟨169, false, (500717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [33, 11, 60, 63, 64, 57, 25], ⟨368, true, (96087/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [31, 48, 9, 25, 60, 16, 53], ⟨457, true, (28713/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [31, 52, 53, 0, 61, 33], ⟨357, false, (13611/25000)⟩⟩]
def state6 : List Endpoint := [⟨357, false, (13611/25000)⟩, ⟨457, true, (28713/200000)⟩, ⟨368, true, (96087/1000000)⟩, ⟨169, false, (500717/1000000)⟩, ⟨369, false, (97673/250000)⟩, ⟨69, false, (534877/1000000)⟩, ⟨16, true, (13567/100000)⟩, ⟨36, true, (110323/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [31, 50, 9, 54, 22, 21, 77], ⟨37, true, (191929/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [32, 51, 10, 55, 76, 7, 20], ⟨67, true, (70801/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [33, 52, 11, 56, 26, 59, 18], ⟨367, true, (110741/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [34, 53, 12, 57, 15, 26, 16], ⟨678, true, (38191/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 53, 54, 21, 22, 19, 59], ⟨457, true, (148831/1000000)⟩⟩, ⟨.polynomial 36, [12, 11, 62], ⟨13, true, (338993/1000000)⟩⟩, ⟨.polynomial 37, [81, 76, 18], ⟨48, true, (64881/200000)⟩⟩, ⟨.polynomial 38, [5, 76, 56], ⟨69, true, (163801/500000)⟩⟩]
def state7 : List Endpoint := [⟨69, true, (163801/500000)⟩, ⟨48, true, (64881/200000)⟩, ⟨13, true, (338993/1000000)⟩, ⟨457, true, (148831/1000000)⟩, ⟨678, true, (38191/250000)⟩, ⟨367, true, (110741/1000000)⟩, ⟨67, true, (70801/500000)⟩, ⟨37, true, (191929/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [16, 72, 5], ⟨237, true, (162589/500000)⟩⟩, ⟨.polynomial 40, [75, 72, 23], ⟨249, true, (450133/1000000)⟩⟩, ⟨.polynomial 41, [37, 21, 60], ⟨139, true, (201577/500000)⟩⟩, ⟨.polynomial 42, [6, 65, 64], ⟨145, true, (334831/1000000)⟩⟩, ⟨.polynomial 43, [66, 21, 62], ⟨149, true, (148793/500000)⟩⟩, ⟨.polynomial 44, [30, 63, 62], ⟨169, true, (28803/100000)⟩⟩, ⟨.polynomial 1, [43, 6, 91, 84, 54], ⟨36, true, (111687/1000000)⟩⟩, ⟨.polynomial 2, [94, 43, 92, 82, 53], ⟨38, true, (1627/15625)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (1627/15625)⟩, ⟨36, true, (111687/1000000)⟩, ⟨169, true, (28803/100000)⟩, ⟨149, true, (148793/500000)⟩, ⟨145, true, (334831/1000000)⟩, ⟨139, true, (201577/500000)⟩, ⟨249, true, (450133/1000000)⟩, ⟨237, true, (162589/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 3, [0, 75, 93, 76, 64], ⟨389, true, (123247/1000000)⟩⟩, ⟨.polynomial 4, [2, 6, 94, 74, 63], ⟨369, true, (34463/200000)⟩⟩, ⟨.polynomial 45, [75, 1, 7, 20, 22], ⟨138, true, (128489/1000000)⟩⟩, ⟨.polynomial 6, [13, 7, 93, 80, 53], ⟨14, true, (27759/100000)⟩⟩, ⟨.polynomial 8, [81, 6, 77, 7, 53], ⟨146, true, (44969/200000)⟩⟩, ⟨.polynomial 9, [6, 7, 13, 78, 25], ⟨16, true, (160321/1000000)⟩⟩, ⟨.polynomial 46, [30, 8, 85, 79, 26], ⟨126, true, (6979/62500)⟩⟩, ⟨.polynomial 47, [22, 76, 96, 50, 23], ⟨17, true, (11671/125000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (11671/125000)⟩, ⟨126, true, (6979/62500)⟩, ⟨16, true, (160321/1000000)⟩, ⟨146, true, (44969/200000)⟩, ⟨14, true, (27759/100000)⟩, ⟨138, true, (128489/1000000)⟩, ⟨369, true, (34463/200000)⟩, ⟨389, true, (123247/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (11671/125000)⟩, ⟨126, true, (6979/62500)⟩, ⟨16, true, (160321/1000000)⟩, ⟨146, true, (44969/200000)⟩, ⟨14, true, (27759/100000)⟩, ⟨138, true, (128489/1000000)⟩, ⟨369, true, (34463/200000)⟩, ⟨389, true, (123247/1000000)⟩, ⟨38, true, (1627/15625)⟩, ⟨36, true, (111687/1000000)⟩, ⟨169, true, (28803/100000)⟩, ⟨145, true, (334831/1000000)⟩, ⟨139, true, (201577/500000)⟩, ⟨249, true, (450133/1000000)⟩, ⟨237, true, (162589/500000)⟩, ⟨69, true, (163801/500000)⟩, ⟨48, true, (64881/200000)⟩, ⟨678, true, (38191/250000)⟩, ⟨367, true, (110741/1000000)⟩, ⟨37, true, (191929/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨368, true, (96087/1000000)⟩, ⟨69, false, (534877/1000000)⟩, ⟨478, true, (144849/1000000)⟩, ⟨689, true, (122279/500000)⟩, ⟨589, true, (13989/125000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 26, 29, 34, 37, 49, 51, 54, 55, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 10, [16, 25, 61, 50, 36], ⟨489, true, (14449/125000)⟩⟩, ⟨.polynomial 12, [70, 44, 63, 7, 23], ⟨379, true, (150627/1000000)⟩⟩, ⟨.polynomial 14, [67, 1, 63, 51, 39], ⟨589, true, (57939/500000)⟩⟩, ⟨.polynomial 15, [65, 27, 64, 46, 25], ⟨789, true, (40797/250000)⟩⟩, ⟨.polynomial 16, [59, 67, 7, 12, 55, 20, 39], ⟨346, true, (25439/200000)⟩⟩, ⟨.polynomial 48, [56, 66, 15, 13, 17, 68, 40], ⟨369, true, (22157/125000)⟩⟩, ⟨.polynomial 17, [62, 70, 17, 75, 61, 71, 35], ⟨49, true, (432767/1000000)⟩⟩, ⟨.polynomial 49, [62, 22, 58, 0, 2, 71, 46], ⟨146, true, (240837/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (240837/1000000)⟩, ⟨49, true, (432767/1000000)⟩, ⟨369, true, (22157/125000)⟩, ⟨346, true, (25439/200000)⟩, ⟨789, true, (40797/250000)⟩, ⟨589, true, (57939/500000)⟩, ⟨379, true, (150627/1000000)⟩, ⟨489, true, (14449/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [59, 69, 29, 72, 13, 23, 47], ⟨168, true, (141247/1000000)⟩⟩, ⟨.polynomial 51, [25, 3, 8, 18, 2, 30, 43], ⟨346, true, (128371/1000000)⟩⟩, ⟨.polynomial 20, [53, 14, 72, 2, 25, 58, 38], ⟨67, true, (9381/62500)⟩⟩, ⟨.polynomial 22, [27, 55, 10, 11, 72, 59, 48], ⟨178, true, (31577/250000)⟩⟩, ⟨.polynomial 24, [68, 56, 23, 10, 67, 57, 41], ⟨479, true, (123227/1000000)⟩⟩, ⟨.polynomial 25, [22, 80, 3], ⟨34, true, (166529/500000)⟩⟩, ⟨.polynomial 26, [23, 16, 65], ⟨13, true, (22813/62500)⟩⟩, ⟨.polynomial 52, [24, 54, 9], ⟨69, false, (264637/500000)⟩⟩]
def state11 : List Endpoint := [⟨69, false, (264637/500000)⟩, ⟨13, true, (22813/62500)⟩, ⟨34, true, (166529/500000)⟩, ⟨479, true, (123227/1000000)⟩, ⟨178, true, (31577/250000)⟩, ⟨67, true, (9381/62500)⟩, ⟨346, true, (128371/1000000)⟩, ⟨168, true, (141247/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 53, [55, 78, 14], ⟨37, false, (57459/100000)⟩⟩, ⟨.polynomial 54, [83, 17, 64], ⟨15, true, (34921/125000)⟩⟩, ⟨.polynomial 31, [7, 80, 61], ⟨69, true, (10503/31250)⟩⟩, ⟨.polynomial 34, [67, 6, 63], ⟨149, true, (309227/1000000)⟩⟩, ⟨.polynomial 35, [8, 64, 16], ⟨189, true, (11953/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [63, 11, 88, 30, 21, 47, 69], ⟨167, true, (6381/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [62, 73, 24, 31, 90, 78, 33], ⟨456, true, (199239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [63, 74, 25, 32, 16, 76, 3], ⟨469, true, (273719/1000000)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (273719/1000000)⟩, ⟨456, true, (199239/1000000)⟩, ⟨167, true, (6381/62500)⟩, ⟨189, true, (11953/31250)⟩, ⟨149, true, (309227/1000000)⟩, ⟨69, true, (10503/31250)⟩, ⟨15, true, (34921/125000)⟩, ⟨37, false, (57459/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 75, 26, 33, 85, 31, 3], ⟨689, true, (12613/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 43, 14, 34, 41, 79, 48], ⟨468, true, (147677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [65, 20, 7, 35, 11, 90], ⟨16, true, (162627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [66, 25, 89, 46, 35, 61], ⟨78, false, (600829/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [12, 71, 90, 17, 97, 22], ⟨379, true, (15309/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [13, 72, 91, 18, 45, 3, 28], ⟨478, true, (987/6250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [14, 73, 92, 19, 23, 6], ⟨479, true, (62069/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 48, 94, 20, 102, 45, 91], ⟨236, true, (128937/1000000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (128937/1000000)⟩, ⟨479, true, (62069/500000)⟩, ⟨478, true, (987/6250)⟩, ⟨379, true, (15309/100000)⟩, ⟨78, false, (600829/1000000)⟩, ⟨16, true, (162627/1000000)⟩, ⟨468, true, (147677/1000000)⟩, ⟨689, true, (12613/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨236, true, (128937/1000000)⟩, ⟨479, true, (62069/500000)⟩, ⟨478, true, (987/6250)⟩, ⟨379, true, (15309/100000)⟩, ⟨16, true, (162627/1000000)⟩, ⟨468, true, (147677/1000000)⟩, ⟨689, true, (12613/50000)⟩, ⟨456, true, (199239/1000000)⟩, ⟨167, true, (6381/62500)⟩, ⟨149, true, (309227/1000000)⟩, ⟨69, true, (10503/31250)⟩, ⟨15, true, (34921/125000)⟩, ⟨13, true, (22813/62500)⟩, ⟨34, true, (166529/500000)⟩, ⟨346, true, (128371/1000000)⟩, ⟨168, true, (141247/1000000)⟩, ⟨146, true, (240837/1000000)⟩, ⟨369, true, (22157/125000)⟩, ⟨589, true, (57939/500000)⟩, ⟨126, true, (6979/62500)⟩, ⟨138, true, (128489/1000000)⟩, ⟨389, true, (123247/1000000)⟩, ⟨38, true, (1627/15625)⟩, ⟨145, true, (334831/1000000)⟩, ⟨249, true, (450133/1000000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 17, 18, 22, 23, 24, 26, 29, 33, 37, 39, 40, 43, 45, 52, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [34, 6, 10, 63, 22, 69], ⟨36, true, (114093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [34, 52, 20, 1, 25, 54, 10], ⟨469, true, (69601/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [33, 18, 21, 61, 62, 56, 22], ⟨368, true, (96843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [34, 19, 22, 62, 33, 31], ⟨169, false, (249897/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [32, 48, 5, 52, 17, 16, 73], ⟨37, true, (404659/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [33, 49, 6, 53, 72, 9, 15], ⟨67, true, (19077/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [34, 50, 7, 54, 20, 57, 23], ⟨367, true, (114223/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [35, 51, 8, 55, 12, 22, 13], ⟨678, true, (81041/500000)⟩⟩]
def state14 : List Endpoint := [⟨678, true, (81041/500000)⟩, ⟨367, true, (114223/1000000)⟩, ⟨67, true, (19077/125000)⟩, ⟨37, true, (404659/1000000)⟩, ⟨169, false, (249897/500000)⟩, ⟨368, true, (96843/1000000)⟩, ⟨469, true, (69601/250000)⟩, ⟨36, true, (114093/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 51, 52, 16, 31, 15, 57], ⟨457, true, (157767/1000000)⟩⟩, ⟨.polynomial 36, [8, 13, 60], ⟨13, true, (9243/25000)⟩⟩, ⟨.polynomial 0, [49, 9, 27], ⟨69, false, (131717/250000)⟩⟩, ⟨.polynomial 0, [50, 10, 21], ⟨369, false, (92007/250000)⟩⟩, ⟨.polynomial 37, [79, 75, 17], ⟨48, true, (333677/1000000)⟩⟩, ⟨.polynomial 38, [7, 75, 56], ⟨69, true, (42327/125000)⟩⟩, ⟨.polynomial 39, [14, 72, 7], ⟨237, true, (2101/6250)⟩⟩, ⟨.polynomial 40, [74, 72, 13], ⟨249, true, (116101/250000)⟩⟩]
def state15 : List Endpoint := [⟨249, true, (116101/250000)⟩, ⟨237, true, (2101/6250)⟩, ⟨69, true, (42327/125000)⟩, ⟨48, true, (333677/1000000)⟩, ⟨369, false, (92007/250000)⟩, ⟨69, false, (131717/250000)⟩, ⟨13, true, (9243/25000)⟩, ⟨457, true, (157767/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [42, 19, 60], ⟨139, true, (102207/250000)⟩⟩, ⟨.polynomial 42, [8, 65, 64], ⟨145, true, (343767/1000000)⟩⟩, ⟨.polynomial 44, [26, 62, 61], ⟨169, true, (9003/31250)⟩⟩, ⟨.polynomial 1, [41, 5, 88, 82, 53], ⟨36, true, (57197/500000)⟩⟩, ⟨.polynomial 2, [91, 41, 89, 80, 52], ⟨38, true, (2607/25000)⟩⟩, ⟨.polynomial 3, [0, 74, 90, 75, 63], ⟨389, true, (24659/200000)⟩⟩, ⟨.polynomial 45, [73, 0, 5, 19, 10], ⟨138, true, (27747/200000)⟩⟩, ⟨.polynomial 6, [13, 5, 34, 78, 52], ⟨14, true, (146851/500000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (146851/500000)⟩, ⟨138, true, (27747/200000)⟩, ⟨389, true, (24659/200000)⟩, ⟨38, true, (2607/25000)⟩, ⟨36, true, (57197/500000)⟩, ⟨169, true, (9003/31250)⟩, ⟨145, true, (343767/1000000)⟩, ⟨139, true, (102207/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [4, 5, 10, 75, 12], ⟨16, true, (43779/250000)⟩⟩, ⟨.polynomial 46, [25, 6, 82, 76, 13], ⟨126, true, (62217/500000)⟩⟩, ⟨.polynomial 47, [21, 73, 92, 52, 51], ⟨17, true, (96921/1000000)⟩⟩, ⟨.polynomial 10, [14, 45, 88, 77, 63], ⟨489, true, (59149/500000)⟩⟩, ⟨.polynomial 12, [97, 71, 90, 45, 17], ⟨379, true, (153789/1000000)⟩⟩, ⟨.polynomial 14, [94, 1, 90, 78, 66], ⟨589, true, (58391/500000)⟩⟩, ⟨.polynomial 15, [92, 36, 91, 73, 19], ⟨789, true, (41757/250000)⟩⟩, ⟨.polynomial 55, [87, 4, 13, 26, 86, 97, 60], ⟨47, true, (227769/1000000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (227769/1000000)⟩, ⟨789, true, (41757/250000)⟩, ⟨589, true, (58391/500000)⟩, ⟨379, true, (153789/1000000)⟩, ⟨489, true, (59149/500000)⟩, ⟨17, true, (96921/1000000)⟩, ⟨126, true, (62217/500000)⟩, ⟨16, true, (43779/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [87, 95, 48, 11, 83, 19, 67], ⟨346, true, (130637/1000000)⟩⟩, ⟨.polynomial 48, [84, 94, 14, 12, 16, 96, 68], ⟨369, true, (178033/1000000)⟩⟩, ⟨.polynomial 17, [90, 98, 16, 103, 89, 99, 63], ⟨49, true, (13751/31250)⟩⟩, ⟨.polynomial 49, [90, 21, 86, 0, 2, 99, 74], ⟨146, true, (248011/1000000)⟩⟩, ⟨.polynomial 50, [87, 97, 33, 100, 13, 22, 75], ⟨168, true, (147303/1000000)⟩⟩, ⟨.polynomial 51, [24, 3, 9, 17, 2, 34, 71], ⟨346, true, (132447/1000000)⟩⟩, ⟨.polynomial 20, [81, 14, 100, 2, 24, 86, 66], ⟨67, true, (156181/1000000)⟩⟩, ⟨.polynomial 22, [26, 83, 11, 12, 100, 87, 76], ⟨178, true, (64073/500000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (64073/500000)⟩, ⟨67, true, (156181/1000000)⟩, ⟨346, true, (132447/1000000)⟩, ⟨168, true, (147303/1000000)⟩, ⟨146, true, (248011/1000000)⟩, ⟨49, true, (13751/31250)⟩, ⟨369, true, (178033/1000000)⟩, ⟨346, true, (130637/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨178, true, (64073/500000)⟩, ⟨67, true, (156181/1000000)⟩, ⟨346, true, (132447/1000000)⟩, ⟨168, true, (147303/1000000)⟩, ⟨146, true, (248011/1000000)⟩, ⟨369, true, (178033/1000000)⟩, ⟨47, true, (227769/1000000)⟩, ⟨789, true, (41757/250000)⟩, ⟨589, true, (58391/500000)⟩, ⟨379, true, (153789/1000000)⟩, ⟨489, true, (59149/500000)⟩, ⟨17, true, (96921/1000000)⟩, ⟨126, true, (62217/500000)⟩, ⟨16, true, (43779/250000)⟩, ⟨138, true, (27747/200000)⟩, ⟨389, true, (24659/200000)⟩, ⟨38, true, (2607/25000)⟩, ⟨36, true, (57197/500000)⟩, ⟨145, true, (343767/1000000)⟩, ⟨249, true, (116101/250000)⟩, ⟨237, true, (2101/6250)⟩, ⟨48, true, (333677/1000000)⟩, ⟨678, true, (81041/500000)⟩, ⟨367, true, (114223/1000000)⟩, ⟨37, true, (404659/1000000)⟩, ⟨469, true, (69601/250000)⟩, ⟨478, true, (987/6250)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 27, 32, 33, 35, 38, 42, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [58, 46, 18, 9, 57, 47, 31], ⟨479, true, (126077/1000000)⟩⟩, ⟨.polynomial 25, [18, 70, 3], ⟨34, true, (339841/1000000)⟩⟩, ⟨.polynomial 26, [19, 15, 55], ⟨13, true, (38251/100000)⟩⟩, ⟨.polynomial 52, [20, 44, 8], ⟨69, false, (52579/100000)⟩⟩, ⟨.polynomial 53, [45, 68, 13], ⟨37, false, (142857/250000)⟩⟩, ⟨.polynomial 56, [11, 69, 4], ⟨49, true, (223423/500000)⟩⟩, ⟨.polynomial 54, [74, 17, 55], ⟨15, true, (282921/1000000)⟩⟩, ⟨.polynomial 31, [8, 71, 52], ⟨69, true, (342181/1000000)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (342181/1000000)⟩, ⟨15, true, (282921/1000000)⟩, ⟨49, true, (223423/500000)⟩, ⟨37, false, (142857/250000)⟩, ⟨69, false, (52579/100000)⟩, ⟨13, true, (38251/100000)⟩, ⟨34, true, (339841/1000000)⟩, ⟨479, true, (126077/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [58, 7, 54], ⟨149, true, (312077/1000000)⟩⟩, ⟨.polynomial 35, [9, 55, 16], ⟨189, true, (194087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [54, 12, 79, 27, 21, 38, 60], ⟨167, true, (102753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [53, 64, 24, 28, 81, 69, 29], ⟨456, true, (201649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [54, 65, 25, 29, 75, 27, 2], ⟨689, true, (254417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 36, 14, 30, 34, 69, 39], ⟨468, true, (30821/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [55, 23, 78, 38, 30, 50], ⟨78, false, (1867/3125)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [11, 60, 79, 16, 86, 20], ⟨379, true, (77121/500000)⟩⟩]
def state20 : List Endpoint := [⟨379, true, (77121/500000)⟩, ⟨78, false, (1867/3125)⟩, ⟨468, true, (30821/200000)⟩, ⟨689, true, (254417/1000000)⟩, ⟨456, true, (201649/1000000)⟩, ⟨167, true, (102753/1000000)⟩, ⟨189, true, (194087/500000)⟩, ⟨149, true, (312077/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [12, 61, 80, 17, 37, 2, 26], ⟨478, true, (81363/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [13, 62, 81, 18, 11, 42], ⟨479, true, (128279/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 40, 83, 19, 91, 38, 80], ⟨236, true, (130851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [55, 6, 11, 84, 35, 90], ⟨36, true, (114879/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [56, 7, 12, 85, 56], ⟨69, false, (262509/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [56, 74, 33, 2, 40, 76, 12], ⟨469, true, (56263/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 26, 34, 83, 84, 78, 36], ⟨368, true, (3061/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [56, 27, 35, 84, 55, 53], ⟨169, false, (249581/500000)⟩⟩]
def state21 : List Endpoint := [⟨169, false, (249581/500000)⟩, ⟨368, true, (3061/31250)⟩, ⟨469, true, (56263/200000)⟩, ⟨69, false, (262509/500000)⟩, ⟨36, true, (114879/1000000)⟩, ⟨236, true, (130851/1000000)⟩, ⟨479, true, (128279/1000000)⟩, ⟨478, true, (81363/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [54, 70, 6, 74, 22, 21, 95], ⟨37, true, (206557/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [55, 71, 7, 75, 94, 38, 17], ⟨67, true, (78651/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [56, 72, 8, 76, 28, 79, 31], ⟨367, true, (28771/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 73, 9, 77, 13, 30, 14], ⟨678, true, (167513/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 73, 74, 17, 46, 16, 79], ⟨457, true, (159963/1000000)⟩⟩, ⟨.polynomial 36, [9, 42, 82], ⟨13, true, (76599/200000)⟩⟩, ⟨.polynomial 0, [71, 10, 22], ⟨369, false, (361157/1000000)⟩⟩, ⟨.polynomial 37, [100, 96, 17], ⟨48, true, (68021/200000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (68021/200000)⟩, ⟨369, false, (361157/1000000)⟩, ⟨13, true, (76599/200000)⟩, ⟨457, true, (159963/1000000)⟩, ⟨678, true, (167513/1000000)⟩, ⟨367, true, (28771/250000)⟩, ⟨67, true, (78651/500000)⟩, ⟨37, true, (206557/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨48, true, (68021/200000)⟩, ⟨369, false, (361157/1000000)⟩, ⟨13, true, (76599/200000)⟩, ⟨457, true, (159963/1000000)⟩, ⟨678, true, (167513/1000000)⟩, ⟨367, true, (28771/250000)⟩, ⟨67, true, (78651/500000)⟩, ⟨37, true, (206557/500000)⟩, ⟨368, true, (3061/31250)⟩, ⟨469, true, (56263/200000)⟩, ⟨69, false, (262509/500000)⟩, ⟨236, true, (130851/1000000)⟩, ⟨479, true, (128279/1000000)⟩, ⟨478, true, (81363/500000)⟩, ⟨379, true, (77121/500000)⟩, ⟨689, true, (254417/1000000)⟩, ⟨167, true, (102753/1000000)⟩, ⟨15, true, (282921/1000000)⟩, ⟨346, true, (132447/1000000)⟩, ⟨369, true, (178033/1000000)⟩, ⟨47, true, (227769/1000000)⟩, ⟨589, true, (58391/500000)⟩, ⟨389, true, (24659/200000)⟩, ⟨38, true, (2607/25000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 19, 21, 25, 34, 37, 38, 40, 47, 48, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 57, [20, 61, 12], ⟨49, true, (56131/125000)⟩⟩, ⟨.polynomial 38, [7, 62, 43], ⟨69, true, (171651/500000)⟩⟩, ⟨.polynomial 58, [35, 64, 0], ⟨689, false, (436133/1000000)⟩⟩, ⟨.polynomial 39, [14, 60, 8], ⟨237, true, (67787/200000)⟩⟩, ⟨.polynomial 40, [62, 60, 13], ⟨249, true, (93463/200000)⟩⟩, ⟨.polynomial 41, [30, 19, 48], ⟨139, true, (20499/50000)⟩⟩, ⟨.polynomial 42, [9, 53, 52], ⟨145, true, (345963/1000000)⟩⟩, ⟨.polynomial 44, [23, 50, 49], ⟨169, true, (288753/1000000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (288753/1000000)⟩, ⟨145, true, (345963/1000000)⟩, ⟨139, true, (20499/50000)⟩, ⟨249, true, (93463/200000)⟩, ⟨237, true, (67787/200000)⟩, ⟨689, false, (436133/1000000)⟩, ⟨69, true, (171651/500000)⟩, ⟨49, true, (56131/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 1, [31, 6, 76, 70, 41], ⟨36, true, (115013/1000000)⟩⟩, ⟨.polynomial 2, [79, 31, 77, 68, 40], ⟨38, true, (52143/500000)⟩⟩, ⟨.polynomial 3, [0, 62, 78, 63, 51], ⟨389, true, (123297/1000000)⟩⟩, ⟨.polynomial 45, [61, 0, 5, 19, 12], ⟨138, true, (142943/1000000)⟩⟩, ⟨.polynomial 6, [14, 5, 29, 66, 40], ⟨14, true, (483/1600)⟩⟩, ⟨.polynomial 9, [4, 5, 11, 63, 14], ⟨16, true, (180357/1000000)⟩⟩, ⟨.polynomial 59, [76, 33, 12, 22, 11], ⟨36, true, (57533/500000)⟩⟩, ⟨.polynomial 46, [26, 7, 71, 65, 16], ⟨126, true, (64283/500000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (64283/500000)⟩, ⟨36, true, (57533/500000)⟩, ⟨16, true, (180357/1000000)⟩, ⟨14, true, (483/1600)⟩, ⟨138, true, (142943/1000000)⟩, ⟨389, true, (123297/1000000)⟩, ⟨38, true, (52143/500000)⟩, ⟨36, true, (115013/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 47, [23, 62, 81, 41, 40], ⟨17, true, (19673/200000)⟩⟩, ⟨.polynomial 10, [17, 38, 77, 66, 52], ⟨489, true, (23901/200000)⟩⟩, ⟨.polynomial 12, [86, 60, 79, 37, 28], ⟨379, true, (154469/1000000)⟩⟩, ⟨.polynomial 14, [83, 1, 79, 67, 55], ⟨589, true, (23437/200000)⟩⟩, ⟨.polynomial 60, [19, 62, 81, 29, 30], ⟨479, true, (64687/500000)⟩⟩, ⟨.polynomial 15, [82, 36, 81, 63, 31], ⟨789, true, (167999/1000000)⟩⟩, ⟨.polynomial 55, [77, 5, 15, 29, 76, 87, 50], ⟨47, true, (58121/250000)⟩⟩, ⟨.polynomial 48, [73, 83, 15, 13, 17, 85, 57], ⟨369, true, (178271/1000000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (178271/1000000)⟩, ⟨47, true, (58121/250000)⟩, ⟨789, true, (167999/1000000)⟩, ⟨479, true, (64687/500000)⟩, ⟨589, true, (23437/200000)⟩, ⟨379, true, (154469/1000000)⟩, ⟨489, true, (23901/200000)⟩, ⟨17, true, (19673/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [78, 22, 74, 23, 42, 87, 62], ⟨146, true, (3934/15625)⟩⟩, ⟨.polynomial 50, [75, 85, 33, 88, 13, 23, 63], ⟨168, true, (149989/1000000)⟩⟩, ⟨.polynomial 51, [26, 2, 8, 11, 25, 34, 59], ⟨346, true, (67837/500000)⟩⟩, ⟨.polynomial 20, [69, 14, 88, 2, 25, 74, 54], ⟨67, true, (15913/100000)⟩⟩, ⟨.polynomial 22, [28, 71, 10, 11, 88, 75, 64], ⟨178, true, (16151/125000)⟩⟩, ⟨.polynomial 25, [14, 95, 2], ⟨34, true, (17187/50000)⟩⟩, ⟨.polynomial 26, [15, 16, 80], ⟨13, true, (388423/1000000)⟩⟩, ⟨.polynomial 52, [16, 69, 7], ⟨69, false, (6561/12500)⟩⟩]
def state26 : List Endpoint := [⟨69, false, (6561/12500)⟩, ⟨13, true, (388423/1000000)⟩, ⟨34, true, (17187/50000)⟩, ⟨178, true, (16151/125000)⟩, ⟨67, true, (15913/100000)⟩, ⟨346, true, (67837/500000)⟩, ⟨168, true, (149989/1000000)⟩, ⟨146, true, (3934/15625)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 53, [70, 93, 13], ⟨37, false, (142687/250000)⟩⟩, ⟨.polynomial 56, [10, 94, 12], ⟨49, true, (227429/500000)⟩⟩, ⟨.polynomial 31, [6, 95, 76], ⟨69, true, (34513/100000)⟩⟩, ⟨.polynomial 34, [82, 14, 78], ⟨149, true, (157687/500000)⟩⟩, ⟨.polynomial 35, [7, 79, 14], ⟨189, true, (390207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [78, 10, 103, 22, 20, 62, 84], ⟨167, true, (25761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [77, 88, 24, 23, 105, 93, 31], ⟨456, true, (40451/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 89, 25, 24, 99, 28, 2], ⟨689, true, (255067/1000000)⟩⟩]
def state27 : List Endpoint := [⟨689, true, (255067/1000000)⟩, ⟨456, true, (40451/200000)⟩, ⟨167, true, (25761/250000)⟩, ⟨189, true, (390207/1000000)⟩, ⟨149, true, (157687/500000)⟩, ⟨69, true, (34513/100000)⟩, ⟨49, true, (227429/500000)⟩, ⟨37, false, (142687/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 45, 12, 25, 40, 93, 53], ⟨468, true, (78441/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [79, 22, 102, 48, 31, 74], ⟨78, false, (119343/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [10, 84, 103, 14, 110, 18], ⟨379, true, (154551/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [11, 85, 104, 15, 43, 2, 25], ⟨478, true, (82607/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [12, 86, 105, 16, 10, 53], ⟨479, true, (130437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 49, 107, 17, 115, 41, 104], ⟨236, true, (131329/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [79, 6, 11, 108, 36, 114], ⟨36, true, (57617/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [80, 7, 12, 109, 80], ⟨69, false, (32773/62500)⟩⟩]
def state28 : List Endpoint := [⟨69, false, (32773/62500)⟩, ⟨36, true, (57617/500000)⟩, ⟨236, true, (131329/1000000)⟩, ⟨479, true, (130437/1000000)⟩, ⟨478, true, (82607/500000)⟩, ⟨379, true, (154551/1000000)⟩, ⟨78, false, (119343/200000)⟩, ⟨468, true, (78441/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨69, false, (32773/62500)⟩, ⟨36, true, (57617/500000)⟩, ⟨236, true, (131329/1000000)⟩, ⟨479, true, (130437/1000000)⟩, ⟨478, true, (82607/500000)⟩, ⟨379, true, (154551/1000000)⟩, ⟨468, true, (78441/500000)⟩, ⟨689, true, (255067/1000000)⟩, ⟨456, true, (40451/200000)⟩, ⟨167, true, (25761/250000)⟩, ⟨149, true, (157687/500000)⟩, ⟨69, true, (34513/100000)⟩, ⟨13, true, (388423/1000000)⟩, ⟨34, true, (17187/50000)⟩, ⟨346, true, (67837/500000)⟩, ⟨168, true, (149989/1000000)⟩, ⟨146, true, (3934/15625)⟩, ⟨369, true, (178271/1000000)⟩, ⟨47, true, (58121/250000)⟩, ⟨589, true, (23437/200000)⟩, ⟨126, true, (64283/500000)⟩, ⟨16, true, (180357/1000000)⟩, ⟨138, true, (142943/1000000)⟩, ⟨389, true, (123297/1000000)⟩, ⟨38, true, (52143/500000)⟩, ⟨145, true, (345963/1000000)⟩, ⟨249, true, (93463/200000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 17, 18, 21, 22, 23, 24, 25, 28, 32, 34, 36, 37, 38, 41, 43, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [35, 53, 20, 2, 26, 55, 10], ⟨469, true, (70621/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [34, 17, 21, 62, 63, 57, 23], ⟨368, true, (12301/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [35, 18, 22, 63, 34, 32], ⟨169, false, (249479/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [33, 49, 6, 53, 16, 15, 74], ⟨37, true, (208499/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [34, 50, 7, 54, 73, 25, 15], ⟨67, true, (39867/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [35, 51, 8, 55, 19, 58, 22], ⟨367, true, (115699/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [36, 52, 9, 56, 12, 21, 13], ⟨678, true, (84927/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 52, 53, 16, 32, 15, 58], ⟨457, true, (160513/1000000)⟩⟩]
def state29 : List Endpoint := [⟨457, true, (160513/1000000)⟩, ⟨678, true, (84927/500000)⟩, ⟨367, true, (115699/1000000)⟩, ⟨67, true, (39867/250000)⟩, ⟨37, true, (208499/500000)⟩, ⟨169, false, (249479/500000)⟩, ⟨368, true, (12301/125000)⟩, ⟨469, true, (70621/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [49, 9, 19], ⟨369, false, (357853/1000000)⟩⟩, ⟨.polynomial 61, [50, 5, 73], ⟨379, false, (308219/1000000)⟩⟩, ⟨.polynomial 37, [79, 75, 16], ⟨48, true, (171441/500000)⟩⟩, ⟨.polynomial 57, [29, 75, 14], ⟨49, true, (455921/1000000)⟩⟩, ⟨.polynomial 38, [7, 76, 57], ⟨69, true, (86367/250000)⟩⟩, ⟨.polynomial 58, [49, 78, 0], ⟨689, false, (433967/1000000)⟩⟩, ⟨.polynomial 39, [16, 74, 8], ⟨237, true, (85007/250000)⟩⟩, ⟨.polynomial 40, [76, 74, 14], ⟨249, true, (117121/250000)⟩⟩]
def state30 : List Endpoint := [⟨249, true, (117121/250000)⟩, ⟨237, true, (85007/250000)⟩, ⟨689, false, (433967/1000000)⟩, ⟨69, true, (86367/250000)⟩, ⟨49, true, (455921/1000000)⟩, ⟨48, true, (171441/500000)⟩, ⟨379, false, (308219/1000000)⟩, ⟨369, false, (357853/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 41, [44, 21, 62], ⟨139, true, (410289/1000000)⟩⟩, ⟨.polynomial 42, [9, 67, 66], ⟨145, true, (346513/1000000)⟩⟩, ⟨.polynomial 44, [27, 64, 63], ⟨169, true, (72261/250000)⟩⟩, ⟨.polynomial 1, [43, 6, 90, 84, 55], ⟨36, true, (57637/500000)⟩⟩, ⟨.polynomial 45, [73, 43, 3, 18, 11], ⟨138, true, (14487/100000)⟩⟩, ⟨.polynomial 9, [1, 2, 8, 74, 12], ⟨16, true, (18289/100000)⟩⟩, ⟨.polynomial 59, [87, 39, 9, 20, 8], ⟨36, true, (116543/1000000)⟩⟩, ⟨.polynomial 46, [25, 4, 82, 76, 14], ⟨126, true, (26049/200000)⟩⟩]
def state31 : List Endpoint := [⟨126, true, (26049/200000)⟩, ⟨36, true, (116543/1000000)⟩, ⟨16, true, (18289/100000)⟩, ⟨138, true, (14487/100000)⟩, ⟨36, true, (57637/500000)⟩, ⟨169, true, (72261/250000)⟩, ⟨145, true, (346513/1000000)⟩, ⟨139, true, (410289/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [20, 73, 92, 52, 51], ⟨17, true, (99029/1000000)⟩⟩, ⟨.polynomial 62, [21, 70, 89, 19, 15], ⟨67, true, (40183/250000)⟩⟩, ⟨.polynomial 10, [15, 45, 89, 78, 64], ⟨489, true, (24007/200000)⟩⟩, ⟨.polynomial 12, [98, 72, 91, 44, 27], ⟨379, true, (77351/500000)⟩⟩, ⟨.polynomial 14, [95, 1, 91, 79, 67], ⟨589, true, (58681/500000)⟩⟩, ⟨.polynomial 60, [17, 74, 93, 28, 29], ⟨479, true, (1637/12500)⟩⟩, ⟨.polynomial 15, [94, 37, 93, 75, 30], ⟨789, true, (168323/1000000)⟩⟩, ⟨.polynomial 55, [89, 6, 13, 27, 88, 99, 62], ⟨47, true, (234441/1000000)⟩⟩]
def state32 : List Endpoint := [⟨47, true, (234441/1000000)⟩, ⟨789, true, (168323/1000000)⟩, ⟨479, true, (1637/12500)⟩, ⟨589, true, (58681/500000)⟩, ⟨379, true, (77351/500000)⟩, ⟨489, true, (24007/200000)⟩, ⟨67, true, (40183/250000)⟩, ⟨17, true, (99029/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 48, [85, 95, 13, 56, 15, 97, 69], ⟨369, true, (3567/20000)⟩⟩, ⟨.polynomial 49, [90, 20, 86, 21, 47, 99, 74], ⟨146, true, (15881/62500)⟩⟩, ⟨.polynomial 50, [87, 97, 32, 100, 13, 21, 75], ⟨168, true, (151233/1000000)⟩⟩, ⟨.polynomial 51, [24, 2, 8, 12, 23, 33, 71], ⟨346, true, (27511/200000)⟩⟩, ⟨.polynomial 22, [25, 82, 9, 11, 99, 86, 75], ⟨178, true, (5187/40000)⟩⟩, ⟨.polynomial 25, [14, 106, 1], ⟨34, true, (173549/500000)⟩⟩, ⟨.polynomial 26, [15, 16, 91], ⟨13, true, (392433/1000000)⟩⟩, ⟨.polynomial 52, [16, 80, 6], ⟨69, false, (130831/250000)⟩⟩]
def state33 : List Endpoint := [⟨69, false, (130831/250000)⟩, ⟨13, true, (392433/1000000)⟩, ⟨34, true, (173549/500000)⟩, ⟨178, true, (5187/40000)⟩, ⟨346, true, (27511/200000)⟩, ⟨168, true, (151233/1000000)⟩, ⟨146, true, (15881/62500)⟩, ⟨369, true, (3567/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨69, false, (130831/250000)⟩, ⟨13, true, (392433/1000000)⟩, ⟨34, true, (173549/500000)⟩, ⟨178, true, (5187/40000)⟩, ⟨346, true, (27511/200000)⟩, ⟨168, true, (151233/1000000)⟩, ⟨146, true, (15881/62500)⟩, ⟨369, true, (3567/20000)⟩, ⟨47, true, (234441/1000000)⟩, ⟨789, true, (168323/1000000)⟩, ⟨479, true, (1637/12500)⟩, ⟨589, true, (58681/500000)⟩, ⟨379, true, (77351/500000)⟩, ⟨489, true, (24007/200000)⟩, ⟨67, true, (40183/250000)⟩, ⟨17, true, (99029/1000000)⟩, ⟨126, true, (26049/200000)⟩, ⟨36, true, (116543/1000000)⟩, ⟨16, true, (18289/100000)⟩, ⟨138, true, (14487/100000)⟩, ⟨145, true, (346513/1000000)⟩, ⟨249, true, (117121/250000)⟩, ⟨237, true, (85007/250000)⟩, ⟨48, true, (171441/500000)⟩, ⟨678, true, (84927/500000)⟩, ⟨367, true, (115699/1000000)⟩, ⟨37, true, (208499/500000)⟩, ⟨469, true, (70621/250000)⟩, ⟨478, true, (82607/500000)⟩, ⟨689, true, (255067/1000000)⟩, ⟨389, true, (123297/1000000)⟩, ⟨38, true, (52143/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 29, 33, 34, 36, 39, 44, 47, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [46, 68, 12], ⟨37, false, (114103/200000)⟩⟩, ⟨.polynomial 56, [9, 69, 11], ⟨49, true, (458401/1000000)⟩⟩, ⟨.polynomial 31, [16, 70, 52], ⟨69, true, (86683/250000)⟩⟩, ⟨.polynomial 63, [72, 0, 32], ⟨89, true, (694799/1000000)⟩⟩, ⟨.polynomial 63, [73, 1, 45], ⟨689, false, (432703/1000000)⟩⟩, ⟨.polynomial 34, [60, 15, 56], ⟨149, true, (1981/6250)⟩⟩, ⟨.polynomial 35, [9, 57, 15], ⟨189, true, (195499/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [56, 11, 80, 24, 22, 40, 62], ⟨167, true, (20637/200000)⟩⟩]
def state34 : List Endpoint := [⟨167, true, (20637/200000)⟩, ⟨189, true, (195499/500000)⟩, ⟨149, true, (1981/6250)⟩, ⟨689, false, (432703/1000000)⟩, ⟨89, true, (694799/1000000)⟩, ⟨69, true, (86683/250000)⟩, ⟨49, true, (458401/1000000)⟩, ⟨37, false, (114103/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [55, 66, 26, 25, 82, 71, 28], ⟨456, true, (10141/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [56, 67, 27, 26, 5, 39, 2], ⟨689, true, (63987/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [9, 35, 24, 27, 33, 71, 38], ⟨468, true, (158427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [57, 18, 8, 28, 57], ⟨369, false, (177471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [58, 24, 80, 38, 43, 53], ⟨78, false, (298233/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [13, 63, 81, 27, 88, 20], ⟨379, true, (6201/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [14, 64, 82, 28, 37, 3, 27], ⟨478, true, (166459/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [15, 65, 83, 29, 13, 42], ⟨479, true, (65831/500000)⟩⟩]
def state35 : List Endpoint := [⟨479, true, (65831/500000)⟩, ⟨478, true, (166459/1000000)⟩, ⟨379, true, (6201/40000)⟩, ⟨78, false, (298233/500000)⟩, ⟨369, false, (177471/500000)⟩, ⟨468, true, (158427/1000000)⟩, ⟨689, true, (63987/250000)⟩, ⟨456, true, (10141/50000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 40, 85, 30, 93, 38, 83], ⟨236, true, (32879/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 75, 33, 0, 38, 77, 11], ⟨469, true, (4422/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 24, 34, 84, 85, 79, 37], ⟨368, true, (98617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [57, 25, 35, 85, 56, 54], ⟨169, false, (3991/8000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [55, 71, 4, 75, 22, 21, 95], ⟨37, true, (420029/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [56, 72, 5, 76, 25, 79, 28], ⟨367, true, (58023/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 73, 6, 77, 11, 27, 12], ⟨678, true, (171087/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [3, 73, 74, 15, 43, 14, 79], ⟨457, true, (40183/250000)⟩⟩]
def state36 : List Endpoint := [⟨457, true, (40183/250000)⟩, ⟨678, true, (171087/1000000)⟩, ⟨367, true, (58023/500000)⟩, ⟨37, true, (420029/1000000)⟩, ⟨169, false, (3991/8000)⟩, ⟨368, true, (98617/1000000)⟩, ⟨469, true, (4422/15625)⟩, ⟨236, true, (32879/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [70, 92, 10], ⟨37, false, (35637/62500)⟩⟩, ⟨.polynomial 61, [71, 4, 93], ⟨379, false, (76297/250000)⟩⟩, ⟨.polynomial 37, [99, 95, 15], ⟨48, true, (344427/1000000)⟩⟩, ⟨.polynomial 57, [35, 95, 11], ⟨49, true, (459103/1000000)⟩⟩, ⟨.polynomial 58, [97, 25, 18], ⟨89, true, (2174/3125)⟩⟩, ⟨.polynomial 39, [12, 94, 7], ⟨237, true, (170281/500000)⟩⟩, ⟨.polynomial 40, [96, 94, 12], ⟨249, true, (29313/62500)⟩⟩, ⟨.polynomial 41, [64, 17, 82], ⟨139, true, (410763/1000000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (410763/1000000)⟩, ⟨249, true, (29313/62500)⟩, ⟨237, true, (170281/500000)⟩, ⟨89, true, (2174/3125)⟩, ⟨49, true, (459103/1000000)⟩, ⟨48, true, (344427/1000000)⟩, ⟨379, false, (76297/250000)⟩, ⟨37, false, (35637/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨139, true, (410763/1000000)⟩, ⟨249, true, (29313/62500)⟩, ⟨237, true, (170281/500000)⟩, ⟨89, true, (2174/3125)⟩, ⟨49, true, (459103/1000000)⟩, ⟨48, true, (344427/1000000)⟩, ⟨379, false, (76297/250000)⟩, ⟨37, false, (35637/62500)⟩, ⟨457, true, (40183/250000)⟩, ⟨678, true, (171087/1000000)⟩, ⟨367, true, (58023/500000)⟩, ⟨37, true, (420029/1000000)⟩, ⟨368, true, (98617/1000000)⟩, ⟨469, true, (4422/15625)⟩, ⟨236, true, (32879/250000)⟩, ⟨478, true, (166459/1000000)⟩, ⟨379, true, (6201/40000)⟩, ⟨78, false, (298233/500000)⟩, ⟨369, false, (177471/500000)⟩, ⟨689, true, (63987/250000)⟩, ⟨167, true, (20637/200000)⟩, ⟨689, false, (432703/1000000)⟩, ⟨69, true, (86683/250000)⟩, ⟨69, false, (130831/250000)⟩, ⟨346, true, (27511/200000)⟩, ⟨369, true, (3567/20000)⟩, ⟨589, true, (58681/500000)⟩, ⟨36, true, (116543/1000000)⟩, ⟨389, true, (123297/1000000)⟩, ⟨38, true, (52143/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 22, 24, 27, 29, 32, 36, 39, 43, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [8, 53, 52], ⟨145, true, (86683/250000)⟩⟩, ⟨.polynomial 44, [21, 50, 49], ⟨169, true, (57837/200000)⟩⟩, ⟨.polynomial 45, [58, 30, 2, 14, 20], ⟨138, true, (146431/1000000)⟩⟩, ⟨.polynomial 9, [30, 1, 25, 59, 21], ⟨16, true, (929/5000)⟩⟩, ⟨.polynomial 59, [71, 29, 26, 16, 25], ⟨36, true, (23471/200000)⟩⟩, ⟨.polynomial 46, [19, 3, 67, 61, 23], ⟨126, true, (65759/500000)⟩⟩, ⟨.polynomial 47, [17, 58, 76, 37, 36], ⟨17, true, (49773/500000)⟩⟩, ⟨.polynomial 62, [18, 55, 73, 17, 13], ⟨67, true, (81679/500000)⟩⟩]
def state38 : List Endpoint := [⟨67, true, (81679/500000)⟩, ⟨17, true, (49773/500000)⟩, ⟨126, true, (65759/500000)⟩, ⟨36, true, (23471/200000)⟩, ⟨16, true, (929/5000)⟩, ⟨138, true, (146431/1000000)⟩, ⟨169, true, (57837/200000)⟩, ⟨145, true, (86683/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 10, [13, 34, 11, 63, 49], ⟨489, true, (120491/1000000)⟩⟩, ⟨.polynomial 14, [78, 0, 12, 63, 51], ⟨589, true, (117701/1000000)⟩⟩, ⟨.polynomial 60, [14, 58, 76, 23, 33], ⟨479, true, (3297/25000)⟩⟩, ⟨.polynomial 15, [77, 30, 14, 59, 34], ⟨789, true, (169113/1000000)⟩⟩, ⟨.polynomial 55, [73, 5, 11, 23, 72, 82, 46], ⟨47, true, (235867/1000000)⟩⟩, ⟨.polynomial 48, [69, 16, 11, 42, 13, 80, 53], ⟨369, true, (178639/1000000)⟩⟩, ⟨.polynomial 49, [74, 36, 70, 18, 38, 82, 58], ⟨146, true, (51071/200000)⟩⟩, ⟨.polynomial 50, [71, 18, 27, 83, 12, 37, 59], ⟨168, true, (152333/1000000)⟩⟩]
def state39 : List Endpoint := [⟨168, true, (152333/1000000)⟩, ⟨146, true, (51071/200000)⟩, ⟨369, true, (178639/1000000)⟩, ⟨47, true, (235867/1000000)⟩, ⟨789, true, (169113/1000000)⟩, ⟨479, true, (3297/25000)⟩, ⟨589, true, (117701/1000000)⟩, ⟨489, true, (120491/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 64, [3, 28, 31, 11, 21, 26, 33], ⟨346, true, (69379/500000)⟩⟩, ⟨.polynomial 22, [22, 66, 8, 10, 20, 70, 59], ⟨178, true, (130163/1000000)⟩⟩, ⟨.polynomial 25, [13, 89, 1], ⟨34, true, (349113/1000000)⟩⟩, ⟨.polynomial 26, [14, 15, 75], ⟨13, true, (79231/200000)⟩⟩, ⟨.polynomial 52, [15, 64, 6], ⟨69, false, (522223/1000000)⟩⟩, ⟨.polynomial 56, [8, 87, 10], ⟨49, true, (460747/1000000)⟩⟩, ⟨.polynomial 31, [14, 88, 70], ⟨69, true, (174679/500000)⟩⟩, ⟨.polynomial 63, [90, 0, 42], ⟨89, true, (349153/500000)⟩⟩]
def state40 : List Endpoint := [⟨89, true, (349153/500000)⟩, ⟨69, true, (174679/500000)⟩, ⟨49, true, (460747/1000000)⟩, ⟨69, false, (522223/1000000)⟩, ⟨13, true, (79231/200000)⟩, ⟨34, true, (349113/1000000)⟩, ⟨178, true, (130163/1000000)⟩, ⟨346, true, (69379/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [91, 1, 63], ⟨689, false, (430077/1000000)⟩⟩, ⟨.polynomial 34, [78, 14, 74], ⟨149, true, (7947/25000)⟩⟩, ⟨.polynomial 35, [8, 75, 14], ⟨189, true, (98069/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [74, 10, 98, 22, 20, 58, 80], ⟨167, true, (20659/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [73, 84, 24, 23, 100, 89, 27], ⟨456, true, (50779/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 85, 25, 24, 5, 57, 2], ⟨689, true, (257039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [37, 40, 22, 25, 35, 89, 45], ⟨468, true, (159289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [75, 17, 8, 26, 75], ⟨369, false, (21969/62500)⟩⟩]
def state41 : List Endpoint := [⟨369, false, (21969/62500)⟩, ⟨468, true, (159289/1000000)⟩, ⟨689, true, (257039/1000000)⟩, ⟨456, true, (50779/250000)⟩, ⟨167, true, (20659/200000)⟩, ⟨189, true, (98069/250000)⟩, ⟨149, true, (7947/25000)⟩, ⟨689, false, (430077/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [76, 48, 98, 43, 61, 71], ⟨78, false, (298061/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [12, 81, 99, 25, 106, 19], ⟨379, true, (155403/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [13, 82, 100, 26, 39, 3, 25], ⟨478, true, (167279/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [14, 83, 101, 27, 13, 48], ⟨479, true, (132451/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 45, 103, 28, 111, 38, 101], ⟨236, true, (131621/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [75, 93, 31, 0, 38, 95, 11], ⟨469, true, (283289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 23, 32, 102, 103, 97, 35], ⟨368, true, (49393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [75, 24, 33, 103, 74, 72], ⟨169, false, (124703/250000)⟩⟩]
def state42 : List Endpoint := [⟨169, false, (124703/250000)⟩, ⟨368, true, (49393/500000)⟩, ⟨469, true, (283289/1000000)⟩, ⟨236, true, (131621/1000000)⟩, ⟨479, true, (132451/1000000)⟩, ⟨478, true, (167279/1000000)⟩, ⟨379, true, (155403/1000000)⟩, ⟨78, false, (298061/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨169, false, (124703/250000)⟩, ⟨368, true, (49393/500000)⟩, ⟨469, true, (283289/1000000)⟩, ⟨236, true, (131621/1000000)⟩, ⟨479, true, (132451/1000000)⟩, ⟨478, true, (167279/1000000)⟩, ⟨379, true, (155403/1000000)⟩, ⟨78, false, (298061/500000)⟩, ⟨369, false, (21969/62500)⟩, ⟨468, true, (159289/1000000)⟩, ⟨689, true, (257039/1000000)⟩, ⟨456, true, (50779/250000)⟩, ⟨167, true, (20659/200000)⟩, ⟨689, false, (430077/1000000)⟩, ⟨69, true, (174679/500000)⟩, ⟨69, false, (522223/1000000)⟩, ⟨13, true, (79231/200000)⟩, ⟨34, true, (349113/1000000)⟩, ⟨346, true, (69379/500000)⟩, ⟨168, true, (152333/1000000)⟩, ⟨369, true, (178639/1000000)⟩, ⟨47, true, (235867/1000000)⟩, ⟨589, true, (117701/1000000)⟩, ⟨36, true, (23471/200000)⟩, ⟨145, true, (86683/250000)⟩, ⟨389, true, (123297/1000000)⟩, ⟨38, true, (52143/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 19, 20, 21, 23, 24, 26, 27, 30, 35, 39, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [30, 46, 4, 50, 17, 16, 70], ⟨37, true, (211093/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [31, 47, 5, 51, 19, 54, 21], ⟨367, true, (116311/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [32, 48, 6, 52, 11, 21, 12], ⟨678, true, (172143/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [3, 48, 49, 15, 27, 14, 54], ⟨457, true, (40209/250000)⟩⟩, ⟨.polynomial 61, [45, 67, 10], ⟨37, false, (284907/500000)⟩⟩, ⟨.polynomial 61, [46, 4, 68], ⟨379, false, (303031/1000000)⟩⟩, ⟨.polynomial 37, [74, 70, 15], ⟨48, true, (345289/1000000)⟩⟩, ⟨.polynomial 57, [28, 70, 11], ⟨49, true, (230659/500000)⟩⟩]
def state43 : List Endpoint := [⟨49, true, (230659/500000)⟩, ⟨48, true, (345289/1000000)⟩, ⟨379, false, (303031/1000000)⟩, ⟨37, false, (284907/500000)⟩, ⟨457, true, (40209/250000)⟩, ⟨678, true, (172143/1000000)⟩, ⟨367, true, (116311/1000000)⟩, ⟨37, true, (211093/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 58, [72, 22, 18], ⟨89, true, (699397/1000000)⟩⟩, ⟨.polynomial 39, [12, 69, 7], ⟨237, true, (85233/250000)⟩⟩, ⟨.polynomial 40, [71, 69, 12], ⟨249, true, (469289/1000000)⟩⟩, ⟨.polynomial 41, [39, 17, 57], ⟨139, true, (411141/1000000)⟩⟩, ⟨.polynomial 42, [8, 62, 61], ⟨145, true, (86709/250000)⟩⟩, ⟨.polynomial 44, [25, 59, 58], ⟨169, true, (57859/200000)⟩⟩, ⟨.polynomial 45, [67, 39, 2, 15, 22], ⟨138, true, (148167/1000000)⟩⟩, ⟨.polynomial 9, [38, 1, 29, 68, 23], ⟨16, true, (189017/1000000)⟩⟩]
def state44 : List Endpoint := [⟨16, true, (189017/1000000)⟩, ⟨138, true, (148167/1000000)⟩, ⟨169, true, (57859/200000)⟩, ⟨145, true, (86709/250000)⟩, ⟨139, true, (411141/1000000)⟩, ⟨249, true, (469289/1000000)⟩, ⟨237, true, (85233/250000)⟩, ⟨89, true, (699397/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 59, [80, 36, 30, 17, 29], ⟨36, true, (59437/500000)⟩⟩, ⟨.polynomial 46, [20, 3, 76, 70, 25], ⟨126, true, (33233/250000)⟩⟩, ⟨.polynomial 47, [17, 67, 85, 46, 45], ⟨17, true, (19983/200000)⟩⟩, ⟨.polynomial 62, [18, 64, 82, 17, 13], ⟨67, true, (10329/62500)⟩⟩, ⟨.polynomial 10, [13, 42, 11, 72, 58], ⟨489, true, (60569/500000)⟩⟩, ⟨.polynomial 14, [87, 0, 12, 72, 60], ⟨589, true, (118331/1000000)⟩⟩, ⟨.polynomial 60, [14, 67, 85, 24, 37], ⟨479, true, (132603/1000000)⟩⟩, ⟨.polynomial 15, [86, 33, 14, 68, 38], ⟨789, true, (85163/500000)⟩⟩]
def state45 : List Endpoint := [⟨789, true, (85163/500000)⟩, ⟨479, true, (132603/1000000)⟩, ⟨589, true, (118331/1000000)⟩, ⟨489, true, (60569/500000)⟩, ⟨67, true, (10329/62500)⟩, ⟨17, true, (19983/200000)⟩, ⟨126, true, (33233/250000)⟩, ⟨36, true, (59437/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 55, [82, 5, 11, 23, 81, 91, 55], ⟨47, true, (118429/500000)⟩⟩, ⟨.polynomial 48, [78, 16, 11, 51, 13, 89, 62], ⟨369, true, (89583/500000)⟩⟩, ⟨.polynomial 49, [83, 40, 79, 18, 44, 91, 67], ⟨146, true, (64291/250000)⟩⟩, ⟨.polynomial 50, [80, 18, 28, 92, 12, 41, 68], ⟨168, true, (76993/500000)⟩⟩, ⟨.polynomial 64, [3, 29, 33, 11, 21, 26, 35], ⟨346, true, (69989/500000)⟩⟩, ⟨.polynomial 22, [22, 75, 8, 10, 20, 79, 68], ⟨178, true, (130803/1000000)⟩⟩, ⟨.polynomial 25, [13, 98, 1], ⟨34, true, (87963/250000)⟩⟩, ⟨.polynomial 26, [14, 15, 84], ⟨13, true, (400891/1000000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (400891/1000000)⟩, ⟨34, true, (87963/250000)⟩, ⟨178, true, (130803/1000000)⟩, ⟨346, true, (69989/500000)⟩, ⟨168, true, (76993/500000)⟩, ⟨146, true, (64291/250000)⟩, ⟨369, true, (89583/500000)⟩, ⟨47, true, (118429/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 52, [15, 73, 6], ⟨69, false, (520177/1000000)⟩⟩, ⟨.polynomial 56, [8, 96, 10], ⟨49, true, (462461/1000000)⟩⟩, ⟨.polynomial 31, [14, 97, 79], ⟨69, true, (10977/31250)⟩⟩, ⟨.polynomial 63, [99, 0, 45], ⟨89, true, (701303/1000000)⟩⟩, ⟨.polynomial 63, [100, 1, 72], ⟨689, false, (428171/1000000)⟩⟩, ⟨.polynomial 34, [87, 14, 83], ⟨149, true, (318603/1000000)⟩⟩, ⟨.polynomial 35, [8, 84, 14], ⟨189, true, (394129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [83, 10, 107, 22, 20, 67, 89], ⟨167, true, (51689/500000)⟩⟩]
def state47 : List Endpoint := [⟨167, true, (51689/500000)⟩, ⟨189, true, (394129/1000000)⟩, ⟨149, true, (318603/1000000)⟩, ⟨689, false, (428171/1000000)⟩, ⟨89, true, (701303/1000000)⟩, ⟨69, true, (10977/31250)⟩, ⟨49, true, (462461/1000000)⟩, ⟨69, false, (520177/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨167, true, (51689/500000)⟩, ⟨189, true, (394129/1000000)⟩, ⟨149, true, (318603/1000000)⟩, ⟨689, false, (428171/1000000)⟩, ⟨89, true, (701303/1000000)⟩, ⟨69, true, (10977/31250)⟩, ⟨49, true, (462461/1000000)⟩, ⟨69, false, (520177/1000000)⟩, ⟨13, true, (400891/1000000)⟩, ⟨34, true, (87963/250000)⟩, ⟨346, true, (69989/500000)⟩, ⟨168, true, (76993/500000)⟩, ⟨146, true, (64291/250000)⟩, ⟨369, true, (89583/500000)⟩, ⟨47, true, (118429/500000)⟩, ⟨589, true, (118331/1000000)⟩, ⟨489, true, (60569/500000)⟩, ⟨67, true, (10329/62500)⟩, ⟨126, true, (33233/250000)⟩, ⟨36, true, (59437/500000)⟩, ⟨16, true, (189017/1000000)⟩, ⟨138, true, (148167/1000000)⟩, ⟨145, true, (86709/250000)⟩, ⟨249, true, (469289/1000000)⟩, ⟨237, true, (85233/250000)⟩, ⟨48, true, (345289/1000000)⟩, ⟨37, false, (284907/500000)⟩, ⟨678, true, (172143/1000000)⟩, ⟨367, true, (116311/1000000)⟩, ⟨37, true, (211093/500000)⟩, ⟨469, true, (283289/1000000)⟩, ⟨478, true, (167279/1000000)⟩, ⟨379, true, (155403/1000000)⟩, ⟨389, true, (123297/1000000)⟩, ⟨38, true, (52143/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 24, 25, 27, 29, 30, 33, 35, 37, 38, 39, 42, 45, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [50, 61, 20, 19, 77, 66, 22], ⟨456, true, (101807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [51, 62, 21, 20, 5, 34, 2], ⟨689, true, (129233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [28, 30, 19, 21, 27, 66, 33], ⟨468, true, (159993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [52, 16, 8, 22, 52], ⟨369, false, (348079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [53, 36, 75, 33, 38, 48], ⟨78, false, (595719/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [12, 58, 76, 22, 83, 18], ⟨379, true, (156109/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [13, 59, 77, 23, 31, 3, 22], ⟨478, true, (168159/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [14, 60, 78, 24, 13, 37], ⟨479, true, (133329/1000000)⟩⟩]
def state48 : List Endpoint := [⟨479, true, (133329/1000000)⟩, ⟨478, true, (168159/1000000)⟩, ⟨379, true, (156109/1000000)⟩, ⟨78, false, (595719/1000000)⟩, ⟨369, false, (348079/1000000)⟩, ⟨468, true, (159993/1000000)⟩, ⟨689, true, (129233/500000)⟩, ⟨456, true, (101807/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 35, 80, 25, 88, 32, 78], ⟨236, true, (26341/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [52, 70, 27, 0, 32, 72, 11], ⟨469, true, (70873/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 22, 28, 79, 80, 74, 31], ⟨368, true, (49487/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [52, 23, 29, 80, 51, 49], ⟨169, false, (249371/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [50, 66, 4, 70, 21, 20, 90], ⟨37, true, (212513/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [51, 67, 5, 71, 23, 74, 26], ⟨367, true, (116621/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [52, 68, 6, 72, 11, 25, 12], ⟨678, true, (173587/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [3, 68, 69, 15, 37, 14, 74], ⟨457, true, (80479/500000)⟩⟩]
def state49 : List Endpoint := [⟨457, true, (80479/500000)⟩, ⟨678, true, (173587/1000000)⟩, ⟨367, true, (116621/1000000)⟩, ⟨37, true, (212513/500000)⟩, ⟨169, false, (249371/500000)⟩, ⟨368, true, (49487/500000)⟩, ⟨469, true, (70873/250000)⟩, ⟨236, true, (26341/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [65, 87, 10], ⟨37, false, (142277/250000)⟩⟩, ⟨.polynomial 61, [66, 4, 88], ⟨379, false, (300191/1000000)⟩⟩, ⟨.polynomial 37, [94, 90, 15], ⟨48, true, (345993/1000000)⟩⟩, ⟨.polynomial 57, [33, 90, 11], ⟨49, true, (463187/1000000)⟩⟩, ⟨.polynomial 58, [92, 25, 18], ⟨89, true, (70273/100000)⟩⟩, ⟨.polynomial 39, [12, 89, 7], ⟨237, true, (170663/500000)⟩⟩, ⟨.polynomial 40, [91, 89, 12], ⟨249, true, (117373/250000)⟩⟩, ⟨.polynomial 41, [59, 17, 77], ⟨139, true, (411847/1000000)⟩⟩]
def state50 : List Endpoint := [⟨139, true, (411847/1000000)⟩, ⟨249, true, (117373/250000)⟩, ⟨237, true, (170663/500000)⟩, ⟨89, true, (70273/100000)⟩, ⟨49, true, (463187/1000000)⟩, ⟨48, true, (345993/1000000)⟩, ⟨379, false, (300191/1000000)⟩, ⟨37, false, (142277/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 42, [8, 82, 81], ⟨145, true, (173479/500000)⟩⟩, ⟨.polynomial 44, [25, 79, 78], ⟨169, true, (144689/500000)⟩⟩, ⟨.polynomial 45, [87, 59, 2, 15, 22], ⟨138, true, (4689/31250)⟩⟩, ⟨.polynomial 9, [46, 1, 32, 88, 23], ⟨16, true, (192677/1000000)⟩⟩, ⟨.polynomial 59, [100, 41, 33, 17, 31], ⟨36, true, (120111/1000000)⟩⟩, ⟨.polynomial 46, [20, 3, 96, 90, 25], ⟨126, true, (134341/1000000)⟩⟩, ⟨.polynomial 47, [17, 87, 105, 66, 65], ⟨17, true, (251/2500)⟩⟩, ⟨.polynomial 62, [18, 84, 102, 17, 13], ⟨67, true, (167803/1000000)⟩⟩]
def state51 : List Endpoint := [⟨67, true, (167803/1000000)⟩, ⟨17, true, (251/2500)⟩, ⟨126, true, (134341/1000000)⟩, ⟨36, true, (120111/1000000)⟩, ⟨16, true, (192677/1000000)⟩, ⟨138, true, (4689/31250)⟩, ⟨169, true, (144689/500000)⟩, ⟨145, true, (173479/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨67, true, (167803/1000000)⟩, ⟨17, true, (251/2500)⟩, ⟨126, true, (134341/1000000)⟩, ⟨36, true, (120111/1000000)⟩, ⟨16, true, (192677/1000000)⟩, ⟨138, true, (4689/31250)⟩, ⟨169, true, (144689/500000)⟩, ⟨145, true, (173479/500000)⟩, ⟨139, true, (411847/1000000)⟩, ⟨249, true, (117373/250000)⟩, ⟨237, true, (170663/500000)⟩, ⟨89, true, (70273/100000)⟩, ⟨49, true, (463187/1000000)⟩, ⟨48, true, (345993/1000000)⟩, ⟨37, false, (142277/250000)⟩, ⟨678, true, (173587/1000000)⟩, ⟨367, true, (116621/1000000)⟩, ⟨37, true, (212513/500000)⟩, ⟨368, true, (49487/500000)⟩, ⟨469, true, (70873/250000)⟩, ⟨478, true, (168159/1000000)⟩, ⟨379, true, (156109/1000000)⟩, ⟨78, false, (595719/1000000)⟩, ⟨689, true, (129233/500000)⟩, ⟨69, true, (10977/31250)⟩, ⟨69, false, (520177/1000000)⟩, ⟨346, true, (69989/500000)⟩, ⟨589, true, (118331/1000000)⟩, ⟨389, true, (123297/1000000)⟩, ⟨38, true, (52143/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 25, 26, 27, 30, 37, 39, 42, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 10, [13, 27, 11, 55, 41], ⟨489, true, (60919/500000)⟩⟩, ⟨.polynomial 14, [70, 0, 12, 55, 43], ⟨589, true, (14867/125000)⟩⟩, ⟨.polynomial 60, [14, 50, 68, 21, 27], ⟨479, true, (26699/200000)⟩⟩, ⟨.polynomial 15, [69, 26, 14, 51, 28], ⟨789, true, (171847/1000000)⟩⟩, ⟨.polynomial 55, [65, 5, 11, 21, 64, 74, 38], ⟨47, true, (59539/250000)⟩⟩, ⟨.polynomial 48, [61, 16, 11, 34, 13, 72, 45], ⟨369, true, (89841/500000)⟩⟩, ⟨.polynomial 49, [66, 30, 62, 18, 32, 74, 50], ⟨146, true, (129273/500000)⟩⟩, ⟨.polynomial 50, [63, 18, 25, 75, 12, 31, 51], ⟨168, true, (155539/1000000)⟩⟩]
def state52 : List Endpoint := [⟨168, true, (155539/1000000)⟩, ⟨146, true, (129273/500000)⟩, ⟨369, true, (89841/500000)⟩, ⟨47, true, (59539/250000)⟩, ⟨789, true, (171847/1000000)⟩, ⟨479, true, (26699/200000)⟩, ⟨589, true, (14867/125000)⟩, ⟨489, true, (60919/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 64, [3, 26, 28, 11, 21, 24, 30], ⟨346, true, (28241/200000)⟩⟩, ⟨.polynomial 22, [22, 58, 8, 10, 20, 62, 51], ⟨178, true, (131407/1000000)⟩⟩, ⟨.polynomial 25, [13, 81, 1], ⟨34, true, (88579/250000)⟩⟩, ⟨.polynomial 26, [14, 15, 67], ⟨13, true, (101447/250000)⟩⟩, ⟨.polynomial 52, [15, 56, 6], ⟨69, false, (64803/125000)⟩⟩, ⟨.polynomial 56, [8, 79, 10], ⟨49, true, (464651/1000000)⟩⟩, ⟨.polynomial 31, [14, 80, 62], ⟨69, true, (353803/1000000)⟩⟩, ⟨.polynomial 63, [82, 0, 38], ⟨89, true, (705269/1000000)⟩⟩]
def state53 : List Endpoint := [⟨89, true, (705269/1000000)⟩, ⟨69, true, (353803/1000000)⟩, ⟨49, true, (464651/1000000)⟩, ⟨69, false, (64803/125000)⟩, ⟨13, true, (101447/250000)⟩, ⟨34, true, (88579/250000)⟩, ⟨178, true, (131407/1000000)⟩, ⟨346, true, (28241/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 63, [83, 1, 55], ⟨689, false, (13301/31250)⟩⟩, ⟨.polynomial 34, [70, 14, 66], ⟨149, true, (63899/200000)⟩⟩, ⟨.polynomial 35, [8, 67, 14], ⟨189, true, (198127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [66, 10, 90, 22, 20, 50, 72], ⟨167, true, (20697/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [65, 76, 24, 23, 92, 81, 27], ⟨456, true, (204027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [66, 77, 25, 24, 5, 49, 2], ⟨689, true, (10399/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 38, 22, 25, 35, 81, 42], ⟨468, true, (32141/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [67, 17, 8, 26, 67], ⟨369, false, (344303/1000000)⟩⟩]
def state54 : List Endpoint := [⟨369, false, (344303/1000000)⟩, ⟨468, true, (32141/200000)⟩, ⟨689, true, (10399/40000)⟩, ⟨456, true, (204027/1000000)⟩, ⟨167, true, (20697/200000)⟩, ⟨189, true, (198127/500000)⟩, ⟨149, true, (63899/200000)⟩, ⟨689, false, (13301/31250)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [68, 45, 90, 41, 53, 63], ⟨78, false, (297483/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [12, 73, 91, 25, 98, 19], ⟨379, true, (156729/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [13, 74, 92, 26, 39, 3, 25], ⟨478, true, (169021/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [14, 75, 93, 27, 13, 46], ⟨479, true, (134209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 43, 95, 28, 103, 38, 93], ⟨236, true, (16477/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 85, 31, 0, 38, 87, 11], ⟨469, true, (141861/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 23, 32, 94, 95, 89, 35], ⟨368, true, (99177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [67, 24, 33, 95, 66, 64], ⟨169, false, (31167/62500)⟩⟩]
def state55 : List Endpoint := [⟨169, false, (31167/62500)⟩, ⟨368, true, (99177/1000000)⟩, ⟨469, true, (141861/500000)⟩, ⟨236, true, (16477/125000)⟩, ⟨479, true, (134209/1000000)⟩, ⟨478, true, (169021/1000000)⟩, ⟨379, true, (156729/1000000)⟩, ⟨78, false, (297483/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨169, false, (31167/62500)⟩, ⟨368, true, (99177/1000000)⟩, ⟨469, true, (141861/500000)⟩, ⟨236, true, (16477/125000)⟩, ⟨479, true, (134209/1000000)⟩, ⟨478, true, (169021/1000000)⟩, ⟨379, true, (156729/1000000)⟩, ⟨78, false, (297483/500000)⟩, ⟨369, false, (344303/1000000)⟩, ⟨468, true, (32141/200000)⟩, ⟨689, true, (10399/40000)⟩, ⟨456, true, (204027/1000000)⟩, ⟨167, true, (20697/200000)⟩, ⟨689, false, (13301/31250)⟩, ⟨69, true, (353803/1000000)⟩, ⟨69, false, (64803/125000)⟩, ⟨13, true, (101447/250000)⟩, ⟨34, true, (88579/250000)⟩, ⟨346, true, (28241/200000)⟩, ⟨168, true, (155539/1000000)⟩, ⟨369, true, (89841/500000)⟩, ⟨47, true, (59539/250000)⟩, ⟨589, true, (14867/125000)⟩, ⟨489, true, (60919/500000)⟩, ⟨67, true, (167803/1000000)⟩, ⟨36, true, (120111/1000000)⟩, ⟨145, true, (173479/500000)⟩, ⟨389, true, (123297/1000000)⟩, ⟨38, true, (52143/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 19, 20, 21, 23, 24, 26, 27, 30, 31, 32, 35, 39, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [32, 47, 4, 51, 17, 16, 71], ⟨37, true, (213879/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [33, 48, 5, 52, 19, 55, 21], ⟨367, true, (11693/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [34, 49, 6, 53, 11, 21, 12], ⟨678, true, (174983/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [3, 49, 50, 15, 29, 14, 55], ⟨457, true, (161067/1000000)⟩⟩, ⟨.polynomial 61, [46, 68, 10], ⟨37, false, (71061/125000)⟩⟩, ⟨.polynomial 61, [47, 4, 11], ⟨79, false, (23373/100000)⟩⟩, ⟨.polynomial 61, [48, 5, 70], ⟨379, false, (297459/1000000)⟩⟩, ⟨.polynomial 37, [76, 72, 16], ⟨48, true, (69341/200000)⟩⟩]
def state56 : List Endpoint := [⟨48, true, (69341/200000)⟩, ⟨379, false, (297459/1000000)⟩, ⟨79, false, (23373/100000)⟩, ⟨37, false, (71061/125000)⟩, ⟨457, true, (161067/1000000)⟩, ⟨678, true, (174983/1000000)⟩, ⟨367, true, (11693/100000)⟩, ⟨37, true, (213879/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 57, [29, 72, 12], ⟨49, true, (93073/200000)⟩⟩, ⟨.polynomial 65, [33, 74, 6], ⟨78, true, (217893/500000)⟩⟩, ⟨.polynomial 65, [17, 75, 7], ⟨67, false, (326983/1000000)⟩⟩, ⟨.polynomial 58, [76, 25, 21], ⟨89, true, (353389/500000)⟩⟩, ⟨.polynomial 39, [15, 73, 10], ⟨237, true, (170873/500000)⟩⟩, ⟨.polynomial 40, [75, 73, 15], ⟨249, true, (234861/500000)⟩⟩, ⟨.polynomial 41, [44, 20, 61], ⟨139, true, (412467/1000000)⟩⟩, ⟨.polynomial 42, [11, 66, 65], ⟨145, true, (347067/1000000)⟩⟩]
def state57 : List Endpoint := [⟨145, true, (347067/1000000)⟩, ⟨139, true, (412467/1000000)⟩, ⟨249, true, (234861/500000)⟩, ⟨237, true, (170873/500000)⟩, ⟨89, true, (353389/500000)⟩, ⟨67, false, (326983/1000000)⟩, ⟨78, true, (217893/500000)⟩, ⟨49, true, (93073/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 44, [28, 63, 62], ⟨169, true, (57897/200000)⟩⟩, ⟨.polynomial 45, [71, 44, 2, 18, 25], ⟨138, true, (30423/200000)⟩⟩, ⟨.polynomial 9, [43, 1, 32, 72, 26], ⟨16, true, (196553/1000000)⟩⟩, ⟨.polynomial 59, [84, 39, 33, 20, 32], ⟨36, true, (1217/10000)⟩⟩, ⟨.polynomial 46, [23, 3, 80, 74, 28], ⟨126, true, (135949/1000000)⟩⟩, ⟨.polynomial 47, [20, 71, 89, 51, 50], ⟨17, true, (100867/1000000)⟩⟩, ⟨.polynomial 62, [21, 68, 86, 20, 15], ⟨67, true, (34059/200000)⟩⟩, ⟨.polynomial 66, [13, 69, 87, 20, 12], ⟨789, true, (173713/1000000)⟩⟩]
def state58 : List Endpoint := [⟨789, true, (173713/1000000)⟩, ⟨67, true, (34059/200000)⟩, ⟨17, true, (100867/1000000)⟩, ⟨126, true, (135949/1000000)⟩, ⟨36, true, (1217/10000)⟩, ⟨16, true, (196553/1000000)⟩, ⟨138, true, (30423/200000)⟩, ⟨169, true, (57897/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 67, [52, 47, 12, 81, 65], ⟨389, true, (24679/200000)⟩⟩, ⟨.polynomial 10, [17, 47, 13, 78, 64], ⟨489, true, (61303/500000)⟩⟩, ⟨.polynomial 14, [93, 0, 14, 78, 66], ⟨589, true, (119643/1000000)⟩⟩, ⟨.polynomial 60, [18, 73, 91, 29, 42], ⟨479, true, (67189/500000)⟩⟩, ⟨.polynomial 55, [87, 6, 12, 27, 86, 96, 61], ⟨47, true, (239401/1000000)⟩⟩, ⟨.polynomial 49, [87, 43, 83, 20, 47, 95, 71], ⟨146, true, (130153/500000)⟩⟩, ⟨.polynomial 50, [84, 18, 31, 96, 12, 44, 72], ⟨168, true, (157381/1000000)⟩⟩, ⟨.polynomial 64, [2, 32, 36, 11, 23, 29, 38], ⟨346, true, (71309/500000)⟩⟩]
def state59 : List Endpoint := [⟨346, true, (71309/500000)⟩, ⟨168, true, (157381/1000000)⟩, ⟨146, true, (130153/500000)⟩, ⟨47, true, (239401/1000000)⟩, ⟨479, true, (67189/500000)⟩, ⟨589, true, (119643/1000000)⟩, ⟨489, true, (61303/500000)⟩, ⟨389, true, (24679/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨346, true, (71309/500000)⟩, ⟨168, true, (157381/1000000)⟩, ⟨146, true, (130153/500000)⟩, ⟨47, true, (239401/1000000)⟩, ⟨479, true, (67189/500000)⟩, ⟨589, true, (119643/1000000)⟩, ⟨489, true, (61303/500000)⟩, ⟨389, true, (24679/200000)⟩, ⟨789, true, (173713/1000000)⟩, ⟨67, true, (34059/200000)⟩, ⟨17, true, (100867/1000000)⟩, ⟨126, true, (135949/1000000)⟩, ⟨36, true, (1217/10000)⟩, ⟨16, true, (196553/1000000)⟩, ⟨138, true, (30423/200000)⟩, ⟨145, true, (347067/1000000)⟩, ⟨139, true, (412467/1000000)⟩, ⟨249, true, (234861/500000)⟩, ⟨237, true, (170873/500000)⟩, ⟨89, true, (353389/500000)⟩, ⟨48, true, (69341/200000)⟩, ⟨79, false, (23373/100000)⟩, ⟨37, false, (71061/125000)⟩, ⟨678, true, (174983/1000000)⟩, ⟨367, true, (11693/100000)⟩, ⟨37, true, (213879/500000)⟩, ⟨469, true, (141861/500000)⟩, ⟨478, true, (169021/1000000)⟩, ⟨379, true, (156729/1000000)⟩, ⟨689, true, (10399/40000)⟩, ⟨38, true, (52143/500000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 24, 26, 27, 29, 30, 31, 34, 37, 38, 42, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 22, [20, 48, 6, 10, 19, 52, 41], ⟨178, true, (66049/500000)⟩⟩, ⟨.polynomial 25, [13, 70, 1], ⟨34, true, (178659/500000)⟩⟩, ⟨.polynomial 26, [14, 15, 57], ⟨13, true, (411253/1000000)⟩⟩, ⟨.polynomial 56, [6, 67, 7], ⟨49, true, (466779/1000000)⟩⟩, ⟨.polynomial 31, [13, 68, 51], ⟨69, true, (71259/200000)⟩⟩, ⟨.polynomial 63, [70, 0, 34], ⟨89, true, (70927/100000)⟩⟩, ⟨.polynomial 63, [71, 1, 45], ⟨689, false, (21157/50000)⟩⟩, ⟨.polynomial 34, [59, 11, 55], ⟨149, true, (160189/500000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (160189/500000)⟩, ⟨689, false, (21157/50000)⟩, ⟨89, true, (70927/100000)⟩, ⟨69, true, (71259/200000)⟩, ⟨49, true, (466779/1000000)⟩, ⟨13, true, (411253/1000000)⟩, ⟨34, true, (178659/500000)⟩, ⟨178, true, (66049/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 35, [7, 56, 16], ⟨189, true, (398811/1000000)⟩⟩, ⟨.polynomial 68, [24], ⟨134, false, (652933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [56, 10, 79, 22, 20, 42, 62], ⟨167, true, (12949/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [55, 66, 24, 23, 82, 27], ⟨369, true, (90223/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 67, 25, 24, 82, 71, 27], ⟨456, true, (204549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [57, 68, 26, 25, 7, 20, 4], ⟨689, true, (65449/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 38, 23, 26, 34, 72, 41], ⟨468, true, (161457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [58, 3, 10, 27, 58], ⟨69, false, (516071/1000000)⟩⟩]
def state61 : List Endpoint := [⟨69, false, (516071/1000000)⟩, ⟨468, true, (161457/1000000)⟩, ⟨689, true, (65449/250000)⟩, ⟨456, true, (204549/1000000)⟩, ⟨369, true, (90223/500000)⟩, ⟨167, true, (12949/125000)⟩, ⟨134, false, (652933/1000000)⟩, ⟨189, true, (398811/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [59, 4, 11, 28, 59], ⟨369, false, (170111/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [60, 45, 81, 42, 47, 56], ⟨78, false, (118861/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [2, 65, 82, 27, 89, 6], ⟨379, true, (157581/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [3, 66, 83, 28, 15, 45], ⟨479, true, (67623/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [2, 43, 85, 29, 41, 59], ⟨69, false, (257807/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 44, 86, 30, 94, 39, 84], ⟨236, true, (5277/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 77, 33, 0, 39, 79, 14], ⟨469, true, (141977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 25, 34, 85, 86, 81, 37], ⟨368, true, (99401/1000000)⟩⟩]
def state62 : List Endpoint := [⟨368, true, (99401/1000000)⟩, ⟨469, true, (141977/500000)⟩, ⟨236, true, (5277/40000)⟩, ⟨69, false, (257807/500000)⟩, ⟨479, true, (67623/500000)⟩, ⟨379, true, (157581/1000000)⟩, ⟨78, false, (118861/200000)⟩, ⟨369, false, (170111/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [60, 26, 35, 86, 59, 58], ⟨169, false, (498593/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [59, 73, 5, 77, 23, 22, 96], ⟨37, true, (86193/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [60, 74, 6, 78, 26, 81, 14], ⟨367, true, (29329/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [61, 75, 7, 79, 12, 28, 13], ⟨678, true, (44157/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [3, 75, 76, 17, 43, 15, 81], ⟨457, true, (40299/250000)⟩⟩, ⟨.polynomial 61, [72, 3, 93], ⟨379, false, (73563/250000)⟩⟩, ⟨.polynomial 37, [99, 95, 15], ⟨48, true, (347457/1000000)⟩⟩, ⟨.polynomial 57, [34, 95, 11], ⟨49, true, (467647/1000000)⟩⟩]
def state63 : List Endpoint := [⟨49, true, (467647/1000000)⟩, ⟨48, true, (347457/1000000)⟩, ⟨379, false, (73563/250000)⟩, ⟨457, true, (40299/250000)⟩, ⟨678, true, (44157/250000)⟩, ⟨367, true, (29329/250000)⟩, ⟨37, true, (86193/200000)⟩, ⟨169, false, (498593/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨49, true, (467647/1000000)⟩, ⟨48, true, (347457/1000000)⟩, ⟨379, false, (73563/250000)⟩, ⟨457, true, (40299/250000)⟩, ⟨678, true, (44157/250000)⟩, ⟨367, true, (29329/250000)⟩, ⟨37, true, (86193/200000)⟩, ⟨368, true, (99401/1000000)⟩, ⟨469, true, (141977/500000)⟩, ⟨236, true, (5277/40000)⟩, ⟨69, false, (257807/500000)⟩, ⟨379, true, (157581/1000000)⟩, ⟨78, false, (118861/200000)⟩, ⟨369, false, (170111/500000)⟩, ⟨689, true, (65449/250000)⟩, ⟨167, true, (12949/125000)⟩, ⟨134, false, (652933/1000000)⟩, ⟨689, false, (21157/50000)⟩, ⟨69, true, (71259/200000)⟩, ⟨589, true, (119643/1000000)⟩, ⟨489, true, (61303/500000)⟩, ⟨389, true, (24679/200000)⟩, ⟨67, true, (34059/200000)⟩, ⟨36, true, (1217/10000)⟩, ⟨138, true, (30423/200000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨58, false, (218108217089/250000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨48, false, (158913/250000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 18, 21, 22, 25, 27, 37, 38, 39, 41, 44, 46, 63, 64, 65, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 65, [22, 51, 4], ⟨78, true, (439923/1000000)⟩⟩, ⟨.polynomial 65, [13, 52, 5], ⟨67, false, (324677/1000000)⟩⟩, ⟨.polynomial 58, [53, 20, 16], ⟨89, true, (711091/1000000)⟩⟩, ⟨.polynomial 39, [12, 51, 8], ⟨237, true, (342241/1000000)⟩⟩, ⟨.polynomial 41, [30, 15, 41], ⟨139, true, (413319/1000000)⟩⟩, ⟨.polynomial 42, [8, 46, 45], ⟨145, true, (86799/250000)⟩⟩, ⟨.polynomial 44, [21, 43, 42], ⟨169, true, (36199/125000)⟩⟩, ⟨.polynomial 2, [65, 28, 63, 56, 35], ⟨38, true, (104299/1000000)⟩⟩]
def state64 : List Endpoint := [⟨38, true, (104299/1000000)⟩, ⟨169, true, (36199/125000)⟩, ⟨145, true, (86799/250000)⟩, ⟨139, true, (413319/1000000)⟩, ⟨237, true, (342241/1000000)⟩, ⟨89, true, (711091/1000000)⟩, ⟨67, false, (324677/1000000)⟩, ⟨78, true, (439923/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 4, [31, 3, 64, 51, 42], ⟨369, true, (180609/1000000)⟩⟩, ⟨.polynomial 69, [55, 33, 54, 53, 25], ⟨358, true, (10999/100000)⟩⟩, ⟨.polynomial 9, [33, 3, 28, 53, 23], ⟨16, true, (100491/500000)⟩⟩, ⟨.polynomial 59, [62, 2, 29, 18, 28], ⟨36, true, (123393/1000000)⟩⟩, ⟨.polynomial 46, [21, 5, 59, 55, 25], ⟨126, true, (68857/500000)⟩⟩, ⟨.polynomial 47, [19, 53, 67, 39, 38], ⟨17, true, (50707/500000)⟩⟩, ⟨.polynomial 62, [20, 50, 64, 19, 16], ⟨67, true, (173287/1000000)⟩⟩, ⟨.polynomial 66, [14, 51, 65, 19, 13], ⟨789, true, (176603/1000000)⟩⟩]
def state65 : List Endpoint := [⟨789, true, (176603/1000000)⟩, ⟨67, true, (173287/1000000)⟩, ⟨17, true, (50707/500000)⟩, ⟨126, true, (68857/500000)⟩, ⟨36, true, (123393/1000000)⟩, ⟨16, true, (100491/500000)⟩, ⟨358, true, (10999/100000)⟩, ⟨369, true, (180609/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 67, [8, 36, 13, 61, 48], ⟨389, true, (62077/500000)⟩⟩, ⟨.polynomial 10, [18, 36, 14, 59, 47], ⟨489, true, (2469/20000)⟩⟩, ⟨.polynomial 12, [74, 54, 68, 9, 28], ⟨379, true, (157751/1000000)⟩⟩, ⟨.polynomial 60, [19, 55, 69, 27, 29], ⟨479, true, (33891/250000)⟩⟩, ⟨.polynomial 70, [25, 17, 56, 12, 1, 71, 32], ⟨369, true, (2834/15625)⟩⟩, ⟨.polynomial 22, [22, 58, 3, 7, 18, 62, 52], ⟨178, true, (26569/200000)⟩⟩, ⟨.polynomial 26, [10, 11, 65], ⟨13, true, (3339/8000)⟩⟩, ⟨.polynomial 31, [8, 73, 59], ⟨69, true, (359287/1000000)⟩⟩]
def state66 : List Endpoint := [⟨69, true, (359287/1000000)⟩, ⟨13, true, (3339/8000)⟩, ⟨178, true, (26569/200000)⟩, ⟨369, true, (2834/15625)⟩, ⟨479, true, (33891/250000)⟩, ⟨379, true, (157751/1000000)⟩, ⟨489, true, (2469/20000)⟩, ⟨389, true, (62077/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨69, true, (359287/1000000)⟩, ⟨13, true, (3339/8000)⟩, ⟨178, true, (26569/200000)⟩, ⟨369, true, (2834/15625)⟩, ⟨479, true, (33891/250000)⟩, ⟨379, true, (157751/1000000)⟩, ⟨389, true, (62077/500000)⟩, ⟨789, true, (176603/1000000)⟩, ⟨67, true, (173287/1000000)⟩, ⟨17, true, (50707/500000)⟩, ⟨126, true, (68857/500000)⟩, ⟨36, true, (123393/1000000)⟩, ⟨16, true, (100491/500000)⟩, ⟨358, true, (10999/100000)⟩, ⟨38, true, (104299/1000000)⟩, ⟨169, true, (36199/125000)⟩, ⟨145, true, (86799/250000)⟩, ⟨237, true, (342241/1000000)⟩, ⟨48, true, (347457/1000000)⟩, ⟨678, true, (44157/250000)⟩, ⟨37, true, (86193/200000)⟩, ⟨236, true, (5277/40000)⟩, ⟨689, true, (65449/250000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨579, false, (15350505783/50000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 25, 28, 30, 33, 38, 49, 50, 51, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 63, [41, 0, 22], ⟨89, true, (714083/1000000)⟩⟩, ⟨.polynomial 71, [22, 11, 37], ⟨123, true, (362639/1000000)⟩⟩, ⟨.polynomial 72, [23, 40, 5], ⟨239, true, (406301/1000000)⟩⟩, ⟨.polynomial 73, [26, 8, 28], ⟨359, false, (6937/10000)⟩⟩, ⟨.polynomial 32, [28, 9, 35], ⟨139, true, (413489/1000000)⟩⟩, ⟨.polynomial 34, [40, 9, 36], ⟨149, true, (80391/250000)⟩⟩, ⟨.polynomial 35, [8, 37, 13], ⟨189, true, (25153/62500)⟩⟩, ⟨.polynomial 68, [23], ⟨134, false, (163201/250000)⟩⟩]
def state67 : List Endpoint := [⟨134, false, (163201/250000)⟩, ⟨189, true, (25153/62500)⟩, ⟨149, true, (80391/250000)⟩, ⟨139, true, (413489/1000000)⟩, ⟨359, false, (6937/10000)⟩, ⟨239, true, (406301/1000000)⟩, ⟨123, true, (362639/1000000)⟩, ⟨89, true, (714083/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [36, 44, 20, 19, 53, 3], ⟨369, true, (181743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [37, 45, 21, 20, 8, 15, 2], ⟨689, true, (6611/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [37, 1, 10, 21, 37], ⟨69, false, (513081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [38, 16, 51, 31, 25, 37], ⟨78, false, (296607/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [1, 42, 52, 20, 11, 2], ⟨789, true, (35473/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 32, 54, 21, 60, 30, 52], ⟨236, true, (66037/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,5, true⟩, [40, 4, 14, 55, 43, 27, 10], ⟨356, false, (219887/500000)⟩⟩]
def state68 : List Endpoint := [⟨356, false, (219887/500000)⟩, ⟨236, true, (66037/500000)⟩, ⟨789, true, (35473/200000)⟩, ⟨78, false, (296607/500000)⟩, ⟨69, false, (513081/1000000)⟩, ⟨689, true, (6611/25000)⟩, ⟨369, true, (181743/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-3339/8000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347457/1000000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-714083/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-406301/1000000),[])]
def factor10 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-362639/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((163201/250000),[])]
def factor13 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-413489/1000000),[])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-80391/250000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-66037/500000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-36199/125000),[])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-100491/500000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-50707/500000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-123393/1000000),[])]
def factor25 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-359287/1000000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (131767441/100000000)
end CoordinateRelation34
def factor34 : Polynomial := [((219887/500000),[4, 13]), ((87790041/100000000),[2, 13]), ((-219887/500000),[12]), ((-87790041/100000000),[2]), ((-131767441/100000000),[6, 13]), ((131767441/100000000),[6]), ((131767441/100000000),[7, 12]), ((-131767441/100000000),[4, 7])]
def factor35 : Polynomial := [(1,[2]),(-1,[4])]
def factor36 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-35473/200000),[])]
def factor41 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (3339/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((3339/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (347457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((347457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (714083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((714083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (406301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((406301/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (362639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((362639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (163201/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((163201/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (413489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((413489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (80391/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((80391/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (66037/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((66037/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (36199/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((36199/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (100491/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((100491/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (50707/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((50707/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (123393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((123393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (359287/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((359287/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (5381/10000) (3049/10000) (131767441/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (5381/10000) (36199/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (36199/125000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (219887/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((219887/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (35473/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((35473/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((5367/40000),(11839/50000)), ((7171/50000),(96171/250000)), ((5999/8000),(802293/1000000)), ((505989/1000000),(604567/1000000)), ((61773/100000),(802293/1000000)), ((719509/1000000),(782617/1000000)), ((445653/1000000),(488811/1000000)), ((56771/250000),(279591/1000000)), ((152459/500000),(338069/1000000)), ((731753/1000000),(12084/15625)), ((464183/500000),1), ((5367/40000),(232753/1000000)), ((286169/1000000),(168829/500000)), ((958773/1000000),1)]

def box0 : Box := [((127599/1000000),(383497/1000000)), ((24973/200000),(505871/1000000)), ((17783/25000),(426847/500000)), ((237513/500000),(763221/1000000)), ((532911/1000000),(426847/500000)), ((616503/1000000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((366321/500000),1), ((127569/1000000),(103941/250000)), ((31213/250000),(31657/55000)), ((427253/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127599/1000000)⟩, ⟨1,1,true,(24973/200000)⟩, ⟨2,2,true,(17783/25000)⟩, ⟨2,13,true,(427253/500000)⟩, ⟨3,0,false,(383497/1000000)⟩, ⟨3,5,true,(616503/1000000)⟩, ⟨4,3,true,(237513/500000)⟩, ⟨4,11,false,(103941/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127599/1000000),(383497/1000000)), ((24973/200000),(87603/200000)), ((17783/25000),(426847/500000)), ((237513/500000),(667537/1000000)), ((532911/1000000),(426847/500000)), ((616503/1000000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((176287/200000),1), ((127601/1000000),(103941/250000)), ((24973/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(409253/500000)⟩, ⟨6,12,false,(533887/1000000)⟩, ⟨7,12,true,(24973/200000)⟩, ⟨8,11,true,(127601/1000000)⟩, ⟨9,1,false,(447393/1000000)⟩, ⟨10,1,false,(87603/200000)⟩, ⟨11,10,true,(176287/200000)⟩, ⟨12,3,false,(667537/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127599/1000000),(383497/1000000)), ((24973/200000),(87603/200000)), ((17783/25000),(426847/500000)), ((237513/500000),(667537/1000000)), ((532911/1000000),(426847/500000)), ((616503/1000000),(173951/200000)), ((33851/125000),(568901/1000000)), ((181213/1000000),(242457/500000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((176287/200000),1), ((127601/1000000),(103941/250000)), ((69829/500000),(533887/1000000)), ((431267/500000),1)]
def cutGroup2 : List Cut := [⟨13,12,true,(69829/500000)⟩, ⟨14,13,true,(431267/500000)⟩, ⟨15,5,false,(173951/200000)⟩, ⟨16,7,true,(181213/1000000)⟩, ⟨17,7,false,(521151/1000000)⟩, ⟨18,6,true,(33851/125000)⟩, ⟨19,6,false,(568901/1000000)⟩, ⟨19,7,false,(242457/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127599/1000000),(383497/1000000)), ((24973/200000),(87603/200000)), ((17783/25000),(426847/500000)), ((237513/500000),(667537/1000000)), ((532911/1000000),(426847/500000)), ((616503/1000000),(173951/200000)), ((33851/125000),(568901/1000000)), ((220599/1000000),(56511/125000)), ((189829/1000000),(219159/500000)), ((647491/1000000),(41791/50000)), ((176287/200000),1), ((127601/1000000),(103941/250000)), ((69829/500000),(533887/1000000)), ((431267/500000),1)]
def cutGroup3 : List Cut := [⟨20,8,true,(136647/1000000)⟩, ⟨21,9,false,(41791/50000)⟩, ⟨22,8,false,(219159/500000)⟩, ⟨23,9,true,(647491/1000000)⟩, ⟨24,7,true,(187107/1000000)⟩, ⟨25,7,false,(56511/125000)⟩, ⟨26,7,true,(220599/1000000)⟩, ⟨27,8,true,(189829/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((127599/1000000),(383497/1000000)), ((1971/15625),(87603/200000)), ((17783/25000),(413879/500000)), ((237513/500000),(667537/1000000)), ((536307/1000000),(413879/500000)), ((616503/1000000),(432423/500000)), ((106681/250000),(568901/1000000)), ((220599/1000000),(333751/1000000)), ((189829/1000000),(219159/500000)), ((647491/1000000),(41791/50000)), ((176287/200000),1), ((127601/1000000),(345381/1000000)), ((69829/500000),(533887/1000000)), ((431267/500000),1)]
def cutGroup4 : List Cut := [⟨28,6,true,(106681/250000)⟩, ⟨29,2,false,(413879/500000)⟩, ⟨29,11,false,(345381/1000000)⟩, ⟨30,4,false,(413879/500000)⟩, ⟨31,5,false,(432423/500000)⟩, ⟨32,1,true,(1971/15625)⟩, ⟨33,4,true,(536307/1000000)⟩, ⟨34,7,false,(333751/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((132551/1000000),(360623/1000000)), ((126997/1000000),(87603/200000)), ((359233/500000),(413879/500000)), ((237529/500000),(667537/1000000)), ((536307/1000000),(413879/500000)), ((318387/500000),(432423/500000)), ((106681/250000),(568901/1000000)), ((220599/1000000),(333751/1000000)), ((189829/1000000),(219159/500000)), ((647491/1000000),(41791/50000)), ((176287/200000),1), ((127601/1000000),(4001/12500)), ((69829/500000),(533887/1000000)), ((885467/1000000),1)]
def cutGroup5 : List Cut := [⟨0,0,true,(132551/1000000)⟩, ⟨1,1,true,(126997/1000000)⟩, ⟨2,2,true,(359233/500000)⟩, ⟨2,13,true,(885467/1000000)⟩, ⟨3,0,false,(360623/1000000)⟩, ⟨3,5,true,(318387/500000)⟩, ⟨4,3,true,(237529/500000)⟩, ⟨4,11,false,(4001/12500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((132551/1000000),(360623/1000000)), ((126997/1000000),(6382/15625)), ((359233/500000),(12908/15625)), ((237529/500000),(329543/500000)), ((536307/1000000),(413879/500000)), ((318387/500000),(432423/500000)), ((106681/250000),(568901/1000000)), ((220599/1000000),(333751/1000000)), ((189829/1000000),(219159/500000)), ((647491/1000000),(41791/50000)), ((182751/200000),1), ((16589/125000),(4001/12500)), ((89061/500000),(253063/500000)), ((885467/1000000),1)]
def cutGroup6 : List Cut := [⟨6,12,false,(253063/500000)⟩, ⟨8,11,true,(16589/125000)⟩, ⟨9,1,false,(421457/1000000)⟩, ⟨10,1,false,(6382/15625)⟩, ⟨11,2,false,(12908/15625)⟩, ⟨11,10,true,(182751/200000)⟩, ⟨12,3,false,(329543/500000)⟩, ⟨13,12,true,(89061/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((132551/1000000),(360623/1000000)), ((126997/1000000),(6382/15625)), ((45053/62500),(12908/15625)), ((237529/500000),(329543/500000)), ((536307/1000000),(413879/500000)), ((689153/1000000),(856843/1000000)), ((106681/250000),(504887/1000000)), ((220599/1000000),(30167/100000)), ((189829/1000000),(193259/500000)), ((647491/1000000),(820297/1000000)), ((182751/200000),1), ((16589/125000),(4001/12500)), ((4983/25000),(253063/500000)), ((885467/1000000),1)]
def cutGroup7 : List Cut := [⟨15,5,false,(856843/1000000)⟩, ⟨17,12,true,(4983/25000)⟩, ⟨19,2,true,(45053/62500)⟩, ⟨19,5,true,(689153/1000000)⟩, ⟨19,6,false,(504887/1000000)⟩, ⟨19,7,false,(30167/100000)⟩, ⟨21,9,false,(820297/1000000)⟩, ⟨22,8,false,(193259/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((132551/1000000),(17883/62500)), ((126997/1000000),(6382/15625)), ((45053/62500),(12908/15625)), ((237529/500000),(329543/500000)), ((536307/1000000),(12908/15625)), ((689153/1000000),(856843/1000000)), ((108893/250000),(504887/1000000)), ((225619/1000000),(30167/100000)), ((11873/50000),(193259/500000)), ((699401/1000000),(820297/1000000)), ((182751/200000),1), ((16589/125000),(310931/1000000)), ((4983/25000),(6916/15625)), ((885467/1000000),1)]
def cutGroup8 : List Cut := [⟨23,9,true,(699401/1000000)⟩, ⟨26,0,false,(17883/62500)⟩, ⟨26,7,true,(225619/1000000)⟩, ⟨26,11,false,(310931/1000000)⟩, ⟨27,8,true,(11873/50000)⟩, ⟨27,12,false,(6916/15625)⟩, ⟨28,6,true,(108893/250000)⟩, ⟨35,4,false,(12908/15625)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((33517/250000),(17883/62500)), ((64771/500000),(6382/15625)), ((45053/62500),(164643/200000)), ((237529/500000),(329543/500000)), ((276081/500000),(164643/200000)), ((689153/1000000),(850937/1000000)), ((108893/250000),(504887/1000000)), ((225619/1000000),(30167/100000)), ((11873/50000),(193259/500000)), ((699401/1000000),(820297/1000000)), ((182751/200000),1), ((5321/40000),(310931/1000000)), ((4983/25000),(6916/15625)), ((885467/1000000),1)]
def cutGroup9 : List Cut := [⟨36,0,true,(5321/40000)⟩, ⟨37,11,true,(5321/40000)⟩, ⟨29,2,false,(164643/200000)⟩, ⟨30,4,false,(164643/200000)⟩, ⟨31,5,false,(850937/1000000)⟩, ⟨32,1,true,(64771/500000)⟩, ⟨33,4,true,(276081/500000)⟩, ⟨0,0,true,(33517/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((33517/250000),(17883/62500)), ((12973/100000),(397051/1000000)), ((732919/1000000),(822851/1000000)), ((482313/1000000),(329543/500000)), ((276081/500000),(164643/200000)), ((689153/1000000),(850937/1000000)), ((108893/250000),(504887/1000000)), ((225619/1000000),(30167/100000)), ((11873/50000),(193259/500000)), ((699401/1000000),(820297/1000000)), ((182751/200000),1), ((26821/200000),(310931/1000000)), ((4983/25000),(6916/15625)), ((452509/500000),1)]
def cutGroup10 : List Cut := [⟨1,1,true,(12973/100000)⟩, ⟨2,2,true,(732919/1000000)⟩, ⟨2,13,true,(452509/500000)⟩, ⟨4,3,true,(240241/500000)⟩, ⟨8,11,true,(26821/200000)⟩, ⟨10,1,false,(397051/1000000)⟩, ⟨11,2,false,(822851/1000000)⟩, ⟨11,3,true,(482313/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((33517/250000),(17883/62500)), ((12973/100000),(192521/500000)), ((732919/1000000),(822851/1000000)), ((482313/1000000),(644979/1000000)), ((276081/500000),(164643/200000)), ((689153/1000000),(417091/500000)), ((108893/250000),(504887/1000000)), ((225619/1000000),(30167/100000)), ((11873/50000),(193259/500000)), ((699401/1000000),(820297/1000000)), ((464183/500000),1), ((26821/200000),(155439/500000)), ((286169/1000000),(6916/15625)), ((229791/250000),1)]
def cutGroup11 : List Cut := [⟨11,10,true,(464183/500000)⟩, ⟨11,11,false,(155439/500000)⟩, ⟨12,3,false,(644979/1000000)⟩, ⟨13,12,true,(228843/1000000)⟩, ⟨14,5,false,(417091/500000)⟩, ⟨14,13,true,(229791/250000)⟩, ⟨16,1,false,(192521/500000)⟩, ⟨17,12,true,(286169/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((33517/250000),(17883/62500)), ((12973/100000),(192521/500000)), ((5999/8000),(822851/1000000)), ((482313/1000000),(644979/1000000)), ((595551/1000000),(164643/200000)), ((719509/1000000),(417091/500000)), ((108893/250000),(488811/1000000)), ((225619/1000000),(279591/1000000)), ((11873/50000),(340457/1000000)), ((699401/1000000),(12084/15625)), ((464183/500000),1), ((26821/200000),(155439/500000)), ((286169/1000000),(6916/15625)), ((460223/500000),1)]
def cutGroup12 : List Cut := [⟨19,2,true,(5999/8000)⟩, ⟨19,5,true,(719509/1000000)⟩, ⟨19,6,false,(488811/1000000)⟩, ⟨19,7,false,(279591/1000000)⟩, ⟨38,4,true,(595551/1000000)⟩, ⟨39,9,false,(12084/15625)⟩, ⟨39,13,true,(460223/500000)⟩, ⟨22,8,false,(340457/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((33517/250000),(11839/50000)), ((12973/100000),(192521/500000)), ((5999/8000),(822851/1000000)), ((482313/1000000),(604567/1000000)), ((595551/1000000),(164643/200000)), ((719509/1000000),(782617/1000000)), ((108893/250000),(488811/1000000)), ((56771/250000),(279591/1000000)), ((152459/500000),(340457/1000000)), ((731753/1000000),(12084/15625)), ((464183/500000),1), ((26821/200000),(63663/250000)), ((286169/1000000),(168829/500000)), ((460223/500000),1)]
def cutGroup13 : List Cut := [⟨23,3,false,(604567/1000000)⟩, ⟨23,5,false,(782617/1000000)⟩, ⟨23,9,true,(731753/1000000)⟩, ⟨26,0,false,(11839/50000)⟩, ⟨26,7,true,(56771/250000)⟩, ⟨26,11,false,(63663/250000)⟩, ⟨27,8,true,(152459/500000)⟩, ⟨27,12,false,(168829/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((5367/40000),(11839/50000)), ((12973/100000),(192521/500000)), ((5999/8000),(802293/1000000)), ((482313/1000000),(604567/1000000)), ((595551/1000000),(822851/1000000)), ((719509/1000000),(782617/1000000)), ((445653/1000000),(488811/1000000)), ((56771/250000),(279591/1000000)), ((152459/500000),(338069/1000000)), ((731753/1000000),(12084/15625)), ((464183/500000),1), ((5367/40000),(63663/250000)), ((286169/1000000),(168829/500000)), ((958773/1000000),1)]
def cutGroup14 : List Cut := [⟨28,6,true,(445653/1000000)⟩, ⟨28,13,true,(184709/200000)⟩, ⟨40,8,false,(338069/1000000)⟩, ⟨40,13,true,(958773/1000000)⟩, ⟨35,4,false,(822851/1000000)⟩, ⟨36,0,true,(5367/40000)⟩, ⟨37,11,true,(5367/40000)⟩, ⟨29,2,false,(802293/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨29,3,true,(505989/1000000)⟩, ⟨29,11,false,(232753/1000000)⟩, ⟨30,4,false,(802293/1000000)⟩, ⟨31,4,true,(61773/100000)⟩, ⟨32,1,true,(7171/50000)⟩, ⟨41,1,false,(96171/250000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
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
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  exact coordinate_bounds p hbox hs hstate68


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-88673272483/200000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-370635616697/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-307302869791/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-57593001113/125000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-473846006183/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((55790717919/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-15242876543/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-97857886041/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-69134283221/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-404095502171/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  exact ht10

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hp := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
      [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((90191991003/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hn := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
      [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((22677291711/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hm := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (93/1000:ℝ) ≤ |sarea (W 2) (W 7) (W 9)| at hm
  norm_num [vertices,sixConfig,nConfig] at hm hp hn
  rw [le_abs] at hm
  rcases hm with h | h <;> linarith only [h,hp,hn]


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmmpp
