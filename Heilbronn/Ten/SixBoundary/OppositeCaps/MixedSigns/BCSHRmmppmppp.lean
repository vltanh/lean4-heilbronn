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

/-! The scalar contradiction of the BC/SH route Rmmppmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmppp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨28, false, (510396894927/1000000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (286109183719/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (28831097751/55000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,6,9) true (271496910417/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((271496910417/500000000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (140908261143/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-140908261143/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(-1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 51, 41], ⟨369, false, (446217/1000000)⟩⟩, ⟨.polynomial 1, [54, 28, 52, 32, 13], ⟨346, true, (26643/250000)⟩⟩, ⟨.polynomial 2, [53, 28, 51, 29, 14], ⟨369, true, (142309/1000000)⟩⟩, ⟨.polynomial 3, [34, 27, 33, 28, 8], ⟨148, true, (71833/500000)⟩⟩, ⟨.polynomial 4, [56, 29, 51, 35, 8], ⟨14, true, (235813/1000000)⟩⟩, ⟨.polynomial 5, [36, 25, 33, 27, 6], ⟨137, true, (81369/500000)⟩⟩, ⟨.polynomial 6, [37, 24, 33, 27, 8], ⟨146, true, (216549/1000000)⟩⟩, ⟨.polynomial 7, [58, 25, 48, 34, 6], ⟨16, true, (116297/1000000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (116297/1000000)⟩, ⟨146, true, (216549/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨14, true, (235813/1000000)⟩, ⟨148, true, (71833/500000)⟩, ⟨369, true, (142309/1000000)⟩, ⟨346, true, (26643/250000)⟩, ⟨369, false, (446217/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 31, 53, 37, 17], ⟨359, true, (38541/250000)⟩⟩, ⟨.polynomial 9, [58, 24, 49, 6, 17], ⟨379, true, (35809/250000)⟩⟩, ⟨.polynomial 10, [41, 52, 6, 61, 40, 2, 13], ⟨46, true, (47343/500000)⟩⟩, ⟨.polynomial 11, [43, 54, 36, 60, 42, 56, 15], ⟨49, true, (19369/50000)⟩⟩, ⟨.polynomial 12, [37, 2, 32, 41, 34, 3, 14], ⟨457, true, (4389/40000)⟩⟩, ⟨.polynomial 13, [28, 8, 53, 6, 54, 35, 13], ⟨67, true, (16219/125000)⟩⟩, ⟨.polynomial 14, [46, 30, 39, 4, 45, 33, 18], ⟨479, true, (1387/12500)⟩⟩, ⟨.polynomial 15, [66, 4, 13], ⟨34, true, (147129/500000)⟩⟩]
def state1 : List Endpoint := [⟨34, true, (147129/500000)⟩, ⟨479, true, (1387/12500)⟩, ⟨67, true, (16219/125000)⟩, ⟨457, true, (4389/40000)⟩, ⟨49, true, (19369/50000)⟩, ⟨46, true, (47343/500000)⟩, ⟨379, true, (35809/250000)⟩, ⟨359, true, (38541/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 8, 43], ⟨13, true, (302297/1000000)⟩⟩, ⟨.polynomial 17, [3, 57, 32], ⟨69, true, (39469/125000)⟩⟩, ⟨.polynomial 18, [12, 8, 34], ⟨139, true, (199487/500000)⟩⟩, ⟨.polynomial 19, [6, 41, 39], ⟨145, true, (11829/40000)⟩⟩, ⟨.polynomial 20, [42, 5, 36], ⟨149, true, (928/3125)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [35, 57, 10, 76, 71, 59, 51], ⟨368, true, (24261/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [35, 55, 64, 77, 17, 59, 18], ⟨146, true, (55623/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [35, 50, 15, 74, 7, 54], ⟨346, true, (26941/250000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (26941/250000)⟩, ⟨146, true, (55623/250000)⟩, ⟨368, true, (24261/200000)⟩, ⟨149, true, (928/3125)⟩, ⟨145, true, (11829/40000)⟩, ⟨139, true, (199487/500000)⟩, ⟨69, true, (39469/125000)⟩, ⟨13, true, (302297/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [36, 51, 16, 75, 73, 5], ⟨369, true, (9991/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [37, 52, 17, 76, 73, 57, 5], ⟨456, true, (187979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [38, 53, 18, 77, 14, 55, 5], ⟨469, true, (52593/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [38, 5, 69, 78, 71, 21, 44], ⟨167, true, (10483/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [38, 3, 10, 79, 11, 71], ⟨16, true, (127227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [39, 4, 11, 80, 39], ⟨369, false, (81893/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [38, 45, 70, 16, 79, 5], ⟨379, true, (73121/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [39, 46, 71, 17, 19, 4], ⟨479, true, (55693/500000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (55693/500000)⟩, ⟨379, true, (73121/500000)⟩, ⟨369, false, (81893/200000)⟩, ⟨16, true, (127227/1000000)⟩, ⟨167, true, (10483/100000)⟩, ⟨469, true, (52593/200000)⟩, ⟨456, true, (187979/1000000)⟩, ⟨369, true, (9991/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨479, true, (55693/500000)⟩, ⟨379, true, (73121/500000)⟩, ⟨369, false, (81893/200000)⟩, ⟨16, true, (127227/1000000)⟩, ⟨167, true, (10483/100000)⟩, ⟨456, true, (187979/1000000)⟩, ⟨346, true, (26941/250000)⟩, ⟨146, true, (55623/250000)⟩, ⟨368, true, (24261/200000)⟩, ⟨145, true, (11829/40000)⟩, ⟨69, true, (39469/125000)⟩, ⟨46, true, (47343/500000)⟩, ⟨137, true, (81369/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 21, 26, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 59, 62, 63, 64, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 86, 87, 88, 89] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [19, 7, 38, 39, 18, 13], ⟨169, false, (500717/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [14, 27, 1, 31, 12, 4, 11], ⟨67, true, (7041/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [1, 27, 28, 6, 11, 7, 33], ⟨457, true, (148293/1000000)⟩⟩, ⟨.polynomial 21, [54, 14, 9], ⟨34, true, (5909/20000)⟩⟩, ⟨.polynomial 22, [55, 7, 37], ⟨13, true, (313227/1000000)⟩⟩, ⟨.polynomial 23, [56, 48, 13], ⟨38, true, (61461/200000)⟩⟩, ⟨.polynomial 24, [4, 48, 31], ⟨69, true, (16341/50000)⟩⟩, ⟨.polynomial 25, [19, 8, 33], ⟨139, true, (20099/50000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (20099/50000)⟩, ⟨69, true, (16341/50000)⟩, ⟨38, true, (61461/200000)⟩, ⟨13, true, (313227/1000000)⟩, ⟨34, true, (5909/20000)⟩, ⟨457, true, (148293/1000000)⟩, ⟨67, true, (7041/50000)⟩, ⟨169, false, (500717/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [5, 38, 37], ⟨145, true, (334293/1000000)⟩⟩, ⟨.polynomial 27, [13, 35, 34], ⟨169, true, (29083/100000)⟩⟩, ⟨.polynomial 1, [6, 43, 61, 45, 33], ⟨346, true, (53969/500000)⟩⟩, ⟨.polynomial 2, [62, 3, 61, 44, 34], ⟨369, true, (20037/125000)⟩⟩, ⟨.polynomial 3, [47, 44, 46, 3, 29], ⟨148, true, (6187/40000)⟩⟩, ⟨.polynomial 4, [8, 4, 61, 48, 29], ⟨14, true, (267287/1000000)⟩⟩, ⟨.polynomial 7, [65, 4, 7, 47, 16], ⟨16, true, (35071/250000)⟩⟩, ⟨.polynomial 9, [65, 40, 57, 3, 35], ⟨379, true, (146317/1000000)⟩⟩]
def state5 : List Endpoint := [⟨379, true, (146317/1000000)⟩, ⟨16, true, (35071/250000)⟩, ⟨14, true, (267287/1000000)⟩, ⟨148, true, (6187/40000)⟩, ⟨369, true, (20037/125000)⟩, ⟨346, true, (53969/500000)⟩, ⟨169, true, (29083/100000)⟩, ⟨145, true, (334293/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 10, [51, 59, 3, 67, 50, 1, 31], ⟨46, true, (99403/1000000)⟩⟩, ⟨.polynomial 11, [53, 61, 8, 67, 52, 63, 33], ⟨49, true, (43233/100000)⟩⟩, ⟨.polynomial 28, [53, 11, 51, 0, 7, 62, 39], ⟨146, true, (7443/31250)⟩⟩, ⟨.polynomial 13, [44, 5, 61, 0, 12, 49, 32], ⟨67, true, (147657/1000000)⟩⟩, ⟨.polynomial 14, [56, 46, 11, 4, 55, 48, 36], ⟨479, true, (30361/250000)⟩⟩, ⟨.polynomial 15, [72, 4, 10], ⟨34, true, (300341/1000000)⟩⟩, ⟨.polynomial 16, [73, 7, 55], ⟨13, true, (81571/250000)⟩⟩, ⟨.polynomial 17, [3, 65, 48], ⟨69, true, (333657/1000000)⟩⟩]
def state6 : List Endpoint := [⟨69, true, (333657/1000000)⟩, ⟨13, true, (81571/250000)⟩, ⟨34, true, (300341/1000000)⟩, ⟨479, true, (30361/250000)⟩, ⟨67, true, (147657/1000000)⟩, ⟨146, true, (7443/31250)⟩, ⟨49, true, (43233/100000)⟩, ⟨46, true, (99403/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [36, 8, 50], ⟨139, true, (80411/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [49, 64, 8, 78, 19, 65, 59], ⟨368, true, (125613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [49, 59, 11, 77, 4, 61], ⟨346, true, (54327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [50, 60, 12, 78, 77, 2], ⟨369, true, (80153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 61, 13, 79, 77, 64, 19], ⟨456, true, (9681/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [50, 1, 5, 80, 6, 73], ⟨16, true, (17953/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [51, 2, 6, 81, 51], ⟨369, false, (9789/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [51, 56, 73, 11, 81, 3], ⟨379, true, (146319/1000000)⟩⟩]
def state7 : List Endpoint := [⟨379, true, (146319/1000000)⟩, ⟨369, false, (9789/25000)⟩, ⟨16, true, (17953/125000)⟩, ⟨456, true, (9681/50000)⟩, ⟨369, true, (80153/500000)⟩, ⟨346, true, (54327/500000)⟩, ⟨368, true, (125613/1000000)⟩, ⟨139, true, (80411/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨379, true, (146319/1000000)⟩, ⟨369, false, (9789/25000)⟩, ⟨16, true, (17953/125000)⟩, ⟨456, true, (9681/50000)⟩, ⟨346, true, (54327/500000)⟩, ⟨368, true, (125613/1000000)⟩, ⟨69, true, (333657/1000000)⟩, ⟨479, true, (30361/250000)⟩, ⟨46, true, (99403/1000000)⟩, ⟨169, true, (29083/100000)⟩, ⟨145, true, (334293/1000000)⟩, ⟨169, false, (500717/1000000)⟩, ⟨167, true, (10483/100000)⟩, ⟨137, true, (81369/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 8, 11, 15, 22, 23, 31, 36, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [14, 26, 7, 30, 8, 2, 6], ⟨67, true, (151207/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 26, 27, 13, 11, 4, 32], ⟨457, true, (19563/125000)⟩⟩, ⟨.polynomial 21, [52, 10, 6], ⟨34, true, (301057/1000000)⟩⟩, ⟨.polynomial 22, [53, 5, 36], ⟨13, true, (41203/125000)⟩⟩, ⟨.polynomial 23, [54, 46, 9], ⟨38, true, (311613/1000000)⟩⟩, ⟨.polynomial 29, [26, 46, 5], ⟨37, false, (289449/500000)⟩⟩, ⟨.polynomial 24, [5, 47, 31], ⟨69, true, (337207/1000000)⟩⟩, ⟨.polynomial 25, [20, 7, 33], ⟨139, true, (402057/1000000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (402057/1000000)⟩, ⟨69, true, (337207/1000000)⟩, ⟨37, false, (289449/500000)⟩, ⟨38, true, (311613/1000000)⟩, ⟨13, true, (41203/125000)⟩, ⟨34, true, (301057/1000000)⟩, ⟨457, true, (19563/125000)⟩, ⟨67, true, (151207/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [6, 38, 37], ⟨145, true, (42813/125000)⟩⟩, ⟨.polynomial 1, [6, 42, 59, 44, 32], ⟨346, true, (54379/500000)⟩⟩, ⟨.polynomial 2, [60, 2, 59, 43, 33], ⟨369, true, (160307/1000000)⟩⟩, ⟨.polynomial 3, [46, 43, 45, 2, 29], ⟨148, true, (15631/100000)⟩⟩, ⟨.polynomial 4, [8, 3, 59, 47, 29], ⟨14, true, (138439/500000)⟩⟩, ⟨.polynomial 7, [63, 22, 6, 46, 14], ⟨16, true, (74583/500000)⟩⟩, ⟨.polynomial 10, [49, 56, 2, 64, 48, 0, 30], ⟨46, true, (100821/1000000)⟩⟩, ⟨.polynomial 11, [51, 58, 6, 64, 50, 60, 32], ⟨49, true, (87801/200000)⟩⟩]
def state9 : List Endpoint := [⟨49, true, (87801/200000)⟩, ⟨46, true, (100821/1000000)⟩, ⟨16, true, (74583/500000)⟩, ⟨14, true, (138439/500000)⟩, ⟨148, true, (15631/100000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨346, true, (54379/500000)⟩, ⟨145, true, (42813/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [51, 9, 49, 0, 6, 59, 37], ⟨146, true, (122323/500000)⟩⟩, ⟨.polynomial 30, [13, 54, 30, 69, 61, 57, 11], ⟨126, true, (47019/500000)⟩⟩, ⟨.polynomial 13, [43, 5, 59, 1, 11, 48, 32], ⟨67, true, (152349/1000000)⟩⟩, ⟨.polynomial 14, [55, 45, 10, 19, 54, 47, 36], ⟨479, true, (30713/250000)⟩⟩, ⟨.polynomial 15, [70, 5, 10], ⟨34, true, (302579/1000000)⟩⟩, ⟨.polynomial 16, [71, 7, 54], ⟨13, true, (167583/500000)⟩⟩, ⟨.polynomial 17, [3, 63, 47], ⟨69, true, (338349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [47, 61, 8, 75, 18, 62, 57], ⟨368, true, (31567/250000)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (31567/250000)⟩, ⟨69, true, (338349/1000000)⟩, ⟨13, true, (167583/500000)⟩, ⟨34, true, (302579/1000000)⟩, ⟨479, true, (30713/250000)⟩, ⟨67, true, (152349/1000000)⟩, ⟨126, true, (47019/500000)⟩, ⟨146, true, (122323/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [47, 57, 10, 74, 3, 59], ⟨346, true, (108981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 58, 11, 75, 73, 61, 16], ⟨456, true, (194821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [47, 15, 3, 76, 4, 69], ⟨16, true, (9323/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [48, 16, 4, 77, 48], ⟨369, false, (96717/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [48, 11, 10, 66, 47, 42], ⟨169, false, (250333/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 55, 9, 59, 14, 2, 6], ⟨67, true, (38573/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [1, 55, 56, 42, 21, 4, 61], ⟨457, true, (158259/1000000)⟩⟩, ⟨.polynomial 21, [81, 16, 6], ⟨34, true, (151401/500000)⟩⟩]
def state11 : List Endpoint := [⟨34, true, (151401/500000)⟩, ⟨457, true, (158259/1000000)⟩, ⟨67, true, (38573/250000)⟩, ⟨169, false, (250333/500000)⟩, ⟨369, false, (96717/250000)⟩, ⟨16, true, (9323/62500)⟩, ⟨456, true, (194821/1000000)⟩, ⟨346, true, (108981/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨34, true, (151401/500000)⟩, ⟨457, true, (158259/1000000)⟩, ⟨67, true, (38573/250000)⟩, ⟨369, false, (96717/250000)⟩, ⟨16, true, (9323/62500)⟩, ⟨368, true, (31567/250000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨37, false, (289449/500000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨169, true, (29083/100000)⟩, ⟨137, true, (81369/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 4, 5, 8, 21, 26, 32, 41, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [46, 4, 30], ⟨13, true, (5237/15625)⟩⟩, ⟨.polynomial 23, [47, 40, 6], ⟨38, true, (78067/250000)⟩⟩, ⟨.polynomial 24, [4, 40, 24], ⟨69, true, (85073/250000)⟩⟩, ⟨.polynomial 26, [4, 30, 29], ⟨145, true, (344259/1000000)⟩⟩, ⟨.polynomial 1, [4, 34, 50, 36, 24], ⟨346, true, (54507/500000)⟩⟩, ⟨.polynomial 3, [37, 34, 36, 1, 20], ⟨148, true, (156659/1000000)⟩⟩, ⟨.polynomial 4, [5, 2, 49, 38, 20], ⟨14, true, (279791/1000000)⟩⟩, ⟨.polynomial 31, [0, 33, 50, 34, 19], ⟨17, true, (11653/125000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (11653/125000)⟩, ⟨14, true, (279791/1000000)⟩, ⟨148, true, (156659/1000000)⟩, ⟨346, true, (54507/500000)⟩, ⟨145, true, (344259/1000000)⟩, ⟨69, true, (85073/250000)⟩, ⟨38, true, (78067/250000)⟩, ⟨13, true, (5237/15625)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [54, 17, 5, 38, 11], ⟨16, true, (37929/250000)⟩⟩, ⟨.polynomial 10, [41, 48, 3, 55, 40, 0, 22], ⟨46, true, (101211/1000000)⟩⟩, ⟨.polynomial 11, [43, 50, 6, 55, 42, 51, 24], ⟨49, true, (27527/62500)⟩⟩, ⟨.polynomial 28, [43, 8, 41, 0, 6, 51, 29], ⟨146, true, (123253/500000)⟩⟩, ⟨.polynomial 30, [11, 46, 22, 60, 4, 49, 19], ⟨126, true, (18993/200000)⟩⟩, ⟨.polynomial 14, [46, 36, 9, 21, 45, 38, 27], ⟨479, true, (123153/1000000)⟩⟩, ⟨.polynomial 15, [60, 4, 9], ⟨34, true, (12129/40000)⟩⟩, ⟨.polynomial 16, [61, 6, 45], ⟨13, true, (84429/250000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (84429/250000)⟩, ⟨34, true, (12129/40000)⟩, ⟨479, true, (123153/1000000)⟩, ⟨126, true, (18993/200000)⟩, ⟨146, true, (123253/500000)⟩, ⟨49, true, (27527/62500)⟩, ⟨46, true, (101211/1000000)⟩, ⟨16, true, (37929/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [62, 34, 13], ⟨369, false, (15397/40000)⟩⟩, ⟨.polynomial 33, [59, 9, 43], ⟨15, true, (34903/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [39, 53, 8, 66, 16, 54, 49], ⟨368, true, (3949/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [39, 49, 10, 65, 4, 51], ⟨346, true, (4363/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 50, 11, 66, 64, 53, 16], ⟨456, true, (195077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [40, 2, 60, 67, 13, 31, 45], ⟨167, true, (52441/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [39, 10, 9, 57, 38, 33], ⟨169, false, (25031/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [35, 49, 50, 24, 16, 5], ⟨17, true, (93261/1000000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (93261/1000000)⟩, ⟨169, false, (25031/50000)⟩, ⟨167, true, (52441/500000)⟩, ⟨456, true, (195077/1000000)⟩, ⟨346, true, (4363/40000)⟩, ⟨368, true, (3949/31250)⟩, ⟨15, true, (34903/125000)⟩, ⟨369, false, (15397/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [35, 47, 10, 51, 14, 15, 21], ⟨67, true, (38873/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [2, 47, 48, 3, 21, 4, 53], ⟨457, true, (158639/1000000)⟩⟩, ⟨.polynomial 21, [72, 16, 6], ⟨34, true, (151643/500000)⟩⟩, ⟨.polynomial 23, [73, 66, 8], ⟨38, true, (19523/62500)⟩⟩, ⟨.polynomial 34, [70, 4, 54], ⟨15, true, (279261/1000000)⟩⟩, ⟨.polynomial 24, [4, 67, 51], ⟨69, true, (85373/250000)⟩⟩, ⟨.polynomial 26, [4, 57, 56], ⟨145, true, (344639/1000000)⟩⟩, ⟨.polynomial 27, [9, 54, 53], ⟨169, true, (145441/500000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (145441/500000)⟩, ⟨145, true, (344639/1000000)⟩, ⟨69, true, (85373/250000)⟩, ⟨15, true, (279261/1000000)⟩, ⟨38, true, (19523/62500)⟩, ⟨34, true, (151643/500000)⟩, ⟨457, true, (158639/1000000)⟩, ⟨67, true, (38873/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 1, [5, 62, 78, 64, 52], ⟨346, true, (27271/250000)⟩⟩, ⟨.polynomial 3, [65, 62, 64, 2, 48], ⟨148, true, (31347/200000)⟩⟩, ⟨.polynomial 4, [18, 3, 5, 66, 48], ⟨14, true, (17569/62500)⟩⟩, ⟨.polynomial 31, [0, 61, 6, 62, 47], ⟨17, true, (46743/500000)⟩⟩, ⟨.polynomial 7, [82, 4, 6, 66, 19], ⟨16, true, (30557/200000)⟩⟩, ⟨.polynomial 10, [69, 76, 3, 83, 68, 0, 50], ⟨46, true, (50683/500000)⟩⟩, ⟨.polynomial 11, [71, 78, 7, 83, 70, 79, 52], ⟨49, true, (22037/50000)⟩⟩, ⟨.polynomial 28, [71, 9, 69, 0, 6, 79, 57], ⟨146, true, (123599/500000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (123599/500000)⟩, ⟨49, true, (22037/50000)⟩, ⟨46, true, (50683/500000)⟩, ⟨16, true, (30557/200000)⟩, ⟨17, true, (46743/500000)⟩, ⟨14, true, (17569/62500)⟩, ⟨148, true, (31347/200000)⟩, ⟨346, true, (27271/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨146, true, (123599/500000)⟩, ⟨46, true, (50683/500000)⟩, ⟨16, true, (30557/200000)⟩, ⟨17, true, (46743/500000)⟩, ⟨14, true, (17569/62500)⟩, ⟨346, true, (27271/250000)⟩, ⟨145, true, (344639/1000000)⟩, ⟨69, true, (85373/250000)⟩, ⟨38, true, (19523/62500)⟩, ⟨457, true, (158639/1000000)⟩, ⟨13, true, (84429/250000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨37, false, (289449/500000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨24, false, (611112775801/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 2, 3, 4, 5, 7, 9, 10, 12, 14, 24, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 30, [10, 38, 14, 51, 3, 41, 12], ⟨126, true, (11927/125000)⟩⟩, ⟨.polynomial 14, [38, 28, 7, 14, 37, 30, 19], ⟨479, true, (61609/500000)⟩⟩, ⟨.polynomial 15, [51, 3, 7], ⟨34, true, (6069/20000)⟩⟩, ⟨.polynomial 16, [52, 5, 37], ⟨13, true, (67757/200000)⟩⟩, ⟨.polynomial 32, [53, 26, 11], ⟨369, false, (15349/40000)⟩⟩, ⟨.polynomial 33, [51, 8, 35], ⟨15, true, (139743/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [31, 45, 7, 57, 14, 46, 41], ⟨368, true, (126383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [31, 41, 9, 56, 4, 43], ⟨346, true, (27277/250000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (27277/250000)⟩, ⟨368, true, (126383/1000000)⟩, ⟨15, true, (139743/500000)⟩, ⟨369, false, (15349/40000)⟩, ⟨13, true, (67757/200000)⟩, ⟨34, true, (6069/20000)⟩, ⟨479, true, (61609/500000)⟩, ⟨126, true, (11927/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [32, 42, 10, 57, 55, 45, 14], ⟨456, true, (195133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [32, 2, 52, 58, 12, 23, 37], ⟨167, true, (52471/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [31, 10, 9, 49, 30, 25], ⟨169, false, (250299/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [27, 41, 42, 20, 15, 5], ⟨17, true, (23381/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [27, 39, 10, 43, 13, 14, 19], ⟨67, true, (156053/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [2, 39, 40, 3, 19, 4, 45], ⟨457, true, (79361/500000)⟩⟩, ⟨.polynomial 21, [63, 15, 6], ⟨34, true, (151737/500000)⟩⟩, ⟨.polynomial 23, [64, 58, 8], ⟨38, true, (312383/1000000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (312383/1000000)⟩, ⟨34, true, (151737/500000)⟩, ⟨457, true, (79361/500000)⟩, ⟨67, true, (156053/1000000)⟩, ⟨17, true, (23381/250000)⟩, ⟨169, false, (250299/500000)⟩, ⟨167, true, (52471/500000)⟩, ⟨456, true, (195133/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 34, [62, 4, 46], ⟨15, true, (69881/250000)⟩⟩, ⟨.polynomial 24, [4, 59, 43], ⟨69, true, (342053/1000000)⟩⟩, ⟨.polynomial 26, [4, 49, 48], ⟨145, true, (172361/500000)⟩⟩, ⟨.polynomial 27, [9, 46, 45], ⟨169, true, (145471/500000)⟩⟩, ⟨.polynomial 1, [5, 54, 69, 56, 44], ⟨346, true, (13639/125000)⟩⟩, ⟨.polynomial 3, [57, 54, 56, 2, 40], ⟨148, true, (156751/1000000)⟩⟩, ⟨.polynomial 4, [18, 3, 5, 58, 40], ⟨14, true, (56341/200000)⟩⟩, ⟨.polynomial 31, [0, 53, 6, 54, 39], ⟨17, true, (9363/100000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (9363/100000)⟩, ⟨14, true, (56341/200000)⟩, ⟨148, true, (156751/1000000)⟩, ⟨346, true, (13639/125000)⟩, ⟨169, true, (145471/500000)⟩, ⟨145, true, (172361/500000)⟩, ⟨69, true, (342053/1000000)⟩, ⟨15, true, (69881/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 7, [73, 4, 6, 58, 19], ⟨16, true, (153413/1000000)⟩⟩, ⟨.polynomial 10, [61, 68, 3, 74, 60, 0, 42], ⟨46, true, (101453/1000000)⟩⟩, ⟨.polynomial 11, [63, 70, 7, 74, 62, 71, 44], ⟨49, true, (55101/125000)⟩⟩, ⟨.polynomial 28, [63, 9, 61, 0, 6, 71, 49], ⟨146, true, (30939/125000)⟩⟩, ⟨.polynomial 30, [24, 66, 42, 79, 4, 69, 40], ⟨126, true, (95611/1000000)⟩⟩, ⟨.polynomial 14, [66, 56, 10, 42, 65, 58, 47], ⟨479, true, (3851/31250)⟩⟩, ⟨.polynomial 15, [79, 4, 9], ⟨34, true, (60713/200000)⟩⟩, ⟨.polynomial 16, [80, 6, 65], ⟨13, true, (339413/1000000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (339413/1000000)⟩, ⟨34, true, (60713/200000)⟩, ⟨479, true, (3851/31250)⟩, ⟨126, true, (95611/1000000)⟩, ⟨146, true, (30939/125000)⟩, ⟨49, true, (55101/125000)⟩, ⟨46, true, (101453/1000000)⟩, ⟨16, true, (153413/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [81, 54, 14], ⟨369, false, (95791/250000)⟩⟩, ⟨.polynomial 33, [79, 9, 63], ⟨15, true, (27963/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [59, 73, 8, 85, 18, 74, 69], ⟨368, true, (63193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [59, 69, 10, 84, 4, 71], ⟨346, true, (873/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [60, 70, 11, 85, 83, 73, 17], ⟨456, true, (39029/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 2, 80, 86, 13, 51, 65], ⟨167, true, (4199/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [59, 10, 9, 77, 58, 53], ⟨169, false, (125147/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [55, 69, 70, 25, 16, 5], ⟨17, true, (5853/62500)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (5853/62500)⟩, ⟨169, false, (125147/250000)⟩, ⟨167, true, (4199/40000)⟩, ⟨456, true, (39029/200000)⟩, ⟨346, true, (873/8000)⟩, ⟨368, true, (63193/500000)⟩, ⟨15, true, (27963/100000)⟩, ⟨369, false, (95791/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (5853/62500)⟩, ⟨169, false, (125147/250000)⟩, ⟨167, true, (4199/40000)⟩, ⟨456, true, (39029/200000)⟩, ⟨346, true, (873/8000)⟩, ⟨368, true, (63193/500000)⟩, ⟨369, false, (95791/250000)⟩, ⟨13, true, (339413/1000000)⟩, ⟨479, true, (3851/31250)⟩, ⟨46, true, (101453/1000000)⟩, ⟨16, true, (153413/1000000)⟩, ⟨145, true, (172361/500000)⟩, ⟨69, true, (342053/1000000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨37, false, (289449/500000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 10, 14, 15, 21, 22, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [17, 28, 8, 32, 9, 10, 12], ⟨67, true, (156353/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [2, 28, 29, 3, 12, 4, 34], ⟨457, true, (158741/1000000)⟩⟩, ⟨.polynomial 21, [51, 11, 6], ⟨34, true, (151789/500000)⟩⟩, ⟨.polynomial 23, [52, 46, 8], ⟨38, true, (156193/500000)⟩⟩, ⟨.polynomial 34, [50, 4, 35], ⟨15, true, (8739/31250)⟩⟩, ⟨.polynomial 24, [4, 47, 32], ⟨69, true, (342353/1000000)⟩⟩, ⟨.polynomial 26, [4, 38, 37], ⟨145, true, (344741/1000000)⟩⟩, ⟨.polynomial 27, [9, 35, 34], ⟨169, true, (11639/40000)⟩⟩]
def state22 : List Endpoint := [⟨169, true, (11639/40000)⟩, ⟨145, true, (344741/1000000)⟩, ⟨69, true, (342353/1000000)⟩, ⟨15, true, (8739/31250)⟩, ⟨38, true, (156193/500000)⟩, ⟨34, true, (151789/500000)⟩, ⟨457, true, (158741/1000000)⟩, ⟨67, true, (156353/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 1, [5, 43, 57, 45, 34], ⟨346, true, (109127/1000000)⟩⟩, ⟨.polynomial 3, [46, 43, 45, 2, 30], ⟨148, true, (31351/200000)⟩⟩, ⟨.polynomial 4, [17, 3, 5, 47, 30], ⟨14, true, (282031/1000000)⟩⟩, ⟨.polynomial 31, [0, 42, 6, 43, 29], ⟨17, true, (18741/200000)⟩⟩, ⟨.polynomial 7, [61, 4, 6, 47, 18], ⟨16, true, (76859/500000)⟩⟩, ⟨.polynomial 10, [50, 56, 3, 62, 49, 0, 32], ⟨46, true, (50747/500000)⟩⟩, ⟨.polynomial 11, [52, 58, 7, 62, 51, 59, 34], ⟨49, true, (440823/1000000)⟩⟩, ⟨.polynomial 28, [52, 9, 50, 0, 6, 59, 39], ⟨146, true, (123839/500000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (123839/500000)⟩, ⟨49, true, (440823/1000000)⟩, ⟨46, true, (50747/500000)⟩, ⟨16, true, (76859/500000)⟩, ⟨17, true, (18741/200000)⟩, ⟨14, true, (282031/1000000)⟩, ⟨148, true, (31351/200000)⟩, ⟨346, true, (109127/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 30, [23, 55, 32, 67, 4, 57, 30], ⟨126, true, (23931/250000)⟩⟩, ⟨.polynomial 14, [55, 45, 10, 32, 54, 47, 37], ⟨479, true, (30809/250000)⟩⟩, ⟨.polynomial 15, [67, 4, 9], ⟨34, true, (303621/1000000)⟩⟩, ⟨.polynomial 16, [68, 6, 54], ⟨13, true, (169859/500000)⟩⟩, ⟨.polynomial 32, [69, 44, 14], ⟨369, false, (23929/62500)⟩⟩, ⟨.polynomial 33, [67, 9, 52], ⟨15, true, (55941/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [48, 57, 9, 71, 3, 59], ⟨346, true, (109133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [49, 58, 10, 72, 70, 61, 16], ⟨456, true, (48787/250000)⟩⟩]
def state24 : List Endpoint := [⟨456, true, (48787/250000)⟩, ⟨346, true, (109133/1000000)⟩, ⟨15, true, (55941/200000)⟩, ⟨369, false, (23929/62500)⟩, ⟨13, true, (169859/500000)⟩, ⟨34, true, (303621/1000000)⟩, ⟨479, true, (30809/250000)⟩, ⟨126, true, (23931/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 29, 67, 73, 12, 40, 53], ⟨167, true, (3281/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [48, 9, 8, 65, 47, 42], ⟨169, false, (500583/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [44, 57, 58, 24, 15, 4], ⟨17, true, (18743/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 55, 9, 59, 13, 14, 21], ⟨67, true, (78251/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [2, 55, 56, 3, 21, 4, 61], ⟨457, true, (79373/500000)⟩⟩, ⟨.polynomial 21, [78, 15, 6], ⟨34, true, (303627/1000000)⟩⟩, ⟨.polynomial 34, [76, 3, 61], ⟨15, true, (55943/200000)⟩⟩, ⟨.polynomial 24, [3, 73, 58], ⟨69, true, (171251/500000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (171251/500000)⟩, ⟨15, true, (55943/200000)⟩, ⟨34, true, (303627/1000000)⟩, ⟨457, true, (79373/500000)⟩, ⟨67, true, (78251/500000)⟩, ⟨17, true, (18743/200000)⟩, ⟨169, false, (500583/1000000)⟩, ⟨167, true, (3281/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨69, true, (171251/500000)⟩, ⟨15, true, (55943/200000)⟩, ⟨34, true, (303627/1000000)⟩, ⟨457, true, (79373/500000)⟩, ⟨167, true, (3281/31250)⟩, ⟨456, true, (48787/250000)⟩, ⟨369, false, (23929/62500)⟩, ⟨13, true, (169859/500000)⟩, ⟨479, true, (30809/250000)⟩, ⟨38, true, (156193/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨37, false, (289449/500000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 7, 8, 11, 12, 14, 28, 37, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [3, 30, 29], ⟨145, true, (172373/500000)⟩⟩, ⟨.polynomial 27, [5, 27, 26], ⟨169, true, (18187/62500)⟩⟩, ⟨.polynomial 1, [4, 35, 48, 37, 26], ⟨346, true, (54567/500000)⟩⟩, ⟨.polynomial 3, [38, 35, 37, 2, 22], ⟨148, true, (39189/250000)⟩⟩, ⟨.polynomial 4, [11, 3, 5, 39, 22], ⟨14, true, (282191/1000000)⟩⟩, ⟨.polynomial 31, [0, 34, 6, 35, 21], ⟨17, true, (93743/1000000)⟩⟩, ⟨.polynomial 7, [52, 4, 6, 39, 12], ⟨16, true, (153879/1000000)⟩⟩, ⟨.polynomial 10, [42, 48, 3, 53, 41, 0, 24], ⟨46, true, (25379/250000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (25379/250000)⟩, ⟨16, true, (153879/1000000)⟩, ⟨17, true, (93743/1000000)⟩, ⟨14, true, (282191/1000000)⟩, ⟨148, true, (39189/250000)⟩, ⟨346, true, (54567/500000)⟩, ⟨169, true, (18187/62500)⟩, ⟨145, true, (172373/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 11, [44, 50, 7, 53, 43, 51, 26], ⟨49, true, (440827/1000000)⟩⟩, ⟨.polynomial 28, [44, 9, 42, 0, 6, 51, 31], ⟨146, true, (247759/1000000)⟩⟩, ⟨.polynomial 30, [17, 47, 24, 58, 4, 49, 22], ⟨126, true, (95779/1000000)⟩⟩, ⟨.polynomial 15, [57, 3, 8], ⟨34, true, (6073/20000)⟩⟩, ⟨.polynomial 16, [58, 5, 45], ⟨13, true, (339879/1000000)⟩⟩, ⟨.polynomial 32, [59, 35, 13], ⟨369, false, (76543/200000)⟩⟩, ⟨.polynomial 33, [58, 8, 43], ⟨15, true, (279743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [39, 48, 8, 61, 3, 50], ⟨346, true, (54569/500000)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (54569/500000)⟩, ⟨15, true, (279743/1000000)⟩, ⟨369, false, (76543/200000)⟩, ⟨13, true, (339879/1000000)⟩, ⟨34, true, (6073/20000)⟩, ⟨126, true, (95779/1000000)⟩, ⟨146, true, (247759/1000000)⟩, ⟨49, true, (440827/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [39, 26, 57, 62, 10, 30, 43], ⟨167, true, (105001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [38, 7, 6, 55, 37, 32], ⟨169, false, (25029/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [34, 47, 48, 21, 13, 3], ⟨17, true, (23437/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [34, 45, 27, 49, 11, 12, 19], ⟨67, true, (7829/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [35, 46, 28, 50, 4, 53, 31], ⟨367, true, (26951/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [3, 46, 47, 4, 20, 26, 52], ⟨457, true, (39687/250000)⟩⟩, ⟨.polynomial 34, [66, 3, 51], ⟨15, true, (69937/250000)⟩⟩, ⟨.polynomial 24, [3, 63, 48], ⟨69, true, (17129/50000)⟩⟩]
def state28 : List Endpoint := [⟨69, true, (17129/50000)⟩, ⟨15, true, (69937/250000)⟩, ⟨457, true, (39687/250000)⟩, ⟨367, true, (26951/250000)⟩, ⟨67, true, (7829/50000)⟩, ⟨17, true, (23437/250000)⟩, ⟨169, false, (25029/50000)⟩, ⟨167, true, (105001/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨69, true, (17129/50000)⟩, ⟨15, true, (69937/250000)⟩, ⟨457, true, (39687/250000)⟩, ⟨367, true, (26951/250000)⟩, ⟨167, true, (105001/1000000)⟩, ⟨369, false, (76543/200000)⟩, ⟨13, true, (339879/1000000)⟩, ⟨38, true, (156193/500000)⟩, ⟨368, true, (63193/500000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨345, false, (29192825721/62500000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨38, false, (274109062239/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 7, 10, 11, 33, 34, 37, 38, 39, 40, 41, 42, 43, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [30, 29, 3], ⟨237, true, (73451/250000)⟩⟩, ⟨.polynomial 26, [3, 24, 23], ⟨145, true, (86187/250000)⟩⟩, ⟨.polynomial 27, [6, 21, 20], ⟨169, true, (291001/1000000)⟩⟩, ⟨.polynomial 3, [30, 27, 29, 1, 18], ⟨148, true, (156757/1000000)⟩⟩, ⟨.polynomial 4, [10, 2, 5, 31, 18], ⟨14, true, (282273/1000000)⟩⟩, ⟨.polynomial 31, [0, 27, 6, 28, 17], ⟨17, true, (46881/500000)⟩⟩, ⟨.polynomial 7, [43, 3, 6, 31, 11], ⟨16, true, (3849/25000)⟩⟩, ⟨.polynomial 10, [34, 39, 3, 44, 33, 0, 20], ⟨46, true, (101527/1000000)⟩⟩]
def state29 : List Endpoint := [⟨46, true, (101527/1000000)⟩, ⟨16, true, (3849/25000)⟩, ⟨17, true, (46881/500000)⟩, ⟨14, true, (282273/1000000)⟩, ⟨148, true, (156757/1000000)⟩, ⟨169, true, (291001/1000000)⟩, ⟨145, true, (86187/250000)⟩, ⟨237, true, (73451/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 14, [36, 27, 6, 17, 35, 29, 22], ⟨479, true, (123237/1000000)⟩⟩, ⟨.polynomial 16, [46, 2, 34], ⟨13, true, (8499/25000)⟩⟩, ⟨.polynomial 32, [47, 26, 10], ⟨369, false, (382637/1000000)⟩⟩, ⟨.polynomial 33, [46, 5, 33], ⟨15, true, (139881/500000)⟩⟩, ⟨.polynomial 20, [35, 3, 31], ⟨149, true, (309237/1000000)⟩⟩, ⟨.polynomial 36, [11], ⟨134, false, (163813/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [31, 22, 46, 51, 8, 24, 34], ⟨167, true, (52503/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [27, 37, 38, 17, 10, 3], ⟨17, true, (18753/200000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (18753/200000)⟩, ⟨167, true, (52503/500000)⟩, ⟨134, false, (163813/250000)⟩, ⟨149, true, (309237/1000000)⟩, ⟨15, true, (139881/500000)⟩, ⟨369, false, (382637/1000000)⟩, ⟨13, true, (8499/25000)⟩, ⟨479, true, (123237/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [27, 35, 7, 39, 8, 9, 16], ⟨67, true, (156619/1000000)⟩⟩, ⟨.polynomial 34, [52, 1, 39], ⟨15, true, (55953/200000)⟩⟩, ⟨.polynomial 24, [1, 49, 36], ⟨69, true, (342619/1000000)⟩⟩, ⟨.polynomial 27, [4, 38, 37], ⟨169, true, (145503/500000)⟩⟩, ⟨.polynomial 4, [10, 18, 2, 47, 34], ⟨14, true, (56463/200000)⟩⟩, ⟨.polynomial 31, [0, 43, 3, 44, 33], ⟨17, true, (23443/250000)⟩⟩, ⟨.polynomial 7, [59, 2, 3, 47, 11], ⟨16, true, (77001/500000)⟩⟩, ⟨.polynomial 10, [50, 55, 19, 60, 49, 0, 36], ⟨46, true, (101533/1000000)⟩⟩]
def state31 : List Endpoint := [⟨46, true, (101533/1000000)⟩, ⟨16, true, (77001/500000)⟩, ⟨17, true, (23443/250000)⟩, ⟨14, true, (56463/200000)⟩, ⟨169, true, (145503/500000)⟩, ⟨69, true, (342619/1000000)⟩, ⟨15, true, (55953/200000)⟩, ⟨67, true, (156619/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨46, true, (101533/1000000)⟩, ⟨16, true, (77001/500000)⟩, ⟨17, true, (23443/250000)⟩, ⟨14, true, (56463/200000)⟩, ⟨69, true, (342619/1000000)⟩, ⟨134, false, (163813/250000)⟩, ⟨149, true, (309237/1000000)⟩, ⟨237, true, (73451/250000)⟩, ⟨457, true, (39687/250000)⟩, ⟨38, true, (156193/500000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 10, 11, 23, 26, 31, 33, 36, 42, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 16, [26, 1, 16], ⟨13, true, (170001/500000)⟩⟩, ⟨.polynomial 33, [25, 3, 14], ⟨15, true, (69943/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [13, 15, 16, 10, 5, 0], ⟨17, true, (93773/1000000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (93773/1000000)⟩, ⟨15, true, (69943/250000)⟩, ⟨13, true, (170001/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-156193/500000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((163813/250000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-73451/250000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93773/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-101533/1000000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-342619/1000000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor33 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor34 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-170001/500000),[])]
def factor35 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor36 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-309237/1000000),[])]
def factor37 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-146319/1000000),[])]
def factor38 : Polynomial := [(1,[5]),(-1,[3])]
def factor39 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (0,3,9,1) [6, 7] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[5, 12]), ((-93/125),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (163813/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((163813/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨237, true, (73451/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((73451/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (101533/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((101533/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (342619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((342619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := (p.lower_separation p.lowerP).1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (170001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((170001/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (309237/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((309237/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (146319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((146319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,3,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((266251/1000000),(176849/500000)), ((11357/62500),(54449/125000)), ((182991/250000),(772429/1000000)), ((152813/250000),(336473/500000)), ((81751/125000),(772429/1000000)), ((124757/200000),(37727/50000)), ((401689/1000000),(513791/1000000)), ((23023/125000),(12503/40000)), ((221109/1000000),(191253/500000)), ((7007/10000),(792731/1000000)), ((193193/200000),1), ((148629/500000),(162989/500000)), ((102303/500000),(462139/1000000)), ((28653/31250),1)]

def box0 : Box := [((127599/1000000),(45539/100000)), ((24973/200000),(505871/1000000)), ((17783/25000),(838589/1000000)), ((212531/500000),(763221/1000000)), ((532911/1000000),(426847/500000)), ((108921/200000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((366321/500000),1), ((187053/1000000),(564127/1000000)), ((24973/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127599/1000000)⟩, ⟨1,1,true,(24973/200000)⟩, ⟨2,11,true,(187053/1000000)⟩, ⟨3,2,true,(17783/25000)⟩, ⟨3,13,true,(427253/500000)⟩, ⟨4,12,false,(533887/1000000)⟩, ⟨5,12,true,(24973/200000)⟩, ⟨6,2,false,(838589/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127599/1000000),(45539/100000)), ((24973/200000),(487581/1000000)), ((17783/25000),(838589/1000000)), ((509209/1000000),(700157/1000000)), ((532911/1000000),(426847/500000)), ((108921/200000),(872401/1000000)), ((235959/1000000),(121347/200000)), ((65151/500000),(129007/250000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((451961/500000),1), ((187053/1000000),(88213/200000)), ((24973/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(509209/1000000)⟩, ⟨6,10,true,(451961/500000)⟩, ⟨6,11,false,(88213/200000)⟩, ⟨7,3,false,(700157/1000000)⟩, ⟨8,7,true,(65151/500000)⟩, ⟨9,6,false,(121347/200000)⟩, ⟨9,7,false,(129007/250000)⟩, ⟨10,1,false,(487581/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127599/1000000),(45539/100000)), ((24973/200000),(487581/1000000)), ((17783/25000),(838589/1000000)), ((509209/1000000),(700157/1000000)), ((532911/1000000),(426847/500000)), ((108921/200000),(872401/1000000)), ((47229/200000),(121347/200000)), ((146179/1000000),(11219/31250)), ((125903/1000000),(462237/1000000)), ((621243/1000000),(418471/500000)), ((451961/500000),1), ((187053/1000000),(88213/200000)), ((24973/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup2 : List Cut := [⟨11,8,true,(125903/1000000)⟩, ⟨12,9,false,(418471/500000)⟩, ⟨13,6,true,(47229/200000)⟩, ⟨14,8,false,(462237/1000000)⟩, ⟨15,9,true,(621243/1000000)⟩, ⟨16,7,true,(146179/1000000)⟩, ⟨17,7,false,(251183/500000)⟩, ⟨18,7,false,(11219/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((65151/500000),(45539/100000)), ((24973/200000),(487581/1000000)), ((17783/25000),(818751/1000000)), ((509209/1000000),(700157/1000000)), ((532911/1000000),(818751/1000000)), ((108921/200000),(865973/1000000)), ((162993/500000),(121347/200000)), ((146179/1000000),(11219/31250)), ((22157/125000),(462237/1000000)), ((621243/1000000),(418471/500000)), ((451961/500000),1), ((187053/1000000),(378001/1000000)), ((24973/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(22157/125000)⟩, ⟨20,6,true,(162993/500000)⟩, ⟨21,4,false,(838589/1000000)⟩, ⟨22,0,true,(65151/500000)⟩, ⟨23,2,false,(818751/1000000)⟩, ⟨23,11,false,(378001/1000000)⟩, ⟨24,4,false,(818751/1000000)⟩, ⟨25,5,false,(865973/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((159699/1000000),(43091/100000)), ((25283/200000),(468691/1000000)), ((17783/25000),(818751/1000000)), ((509209/1000000),(700157/1000000)), ((110899/200000),(818751/1000000)), ((284257/500000),(865973/1000000)), ((162993/500000),(303271/500000)), ((146179/1000000),(11219/31250)), ((22157/125000),(462237/1000000)), ((621243/1000000),(418471/500000)), ((451961/500000),1), ((187053/1000000),(378001/1000000)), ((25283/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup4 : List Cut := [⟨26,12,true,(25283/200000)⟩, ⟨27,1,true,(25283/200000)⟩, ⟨28,6,false,(303271/500000)⟩, ⟨29,1,false,(468691/1000000)⟩, ⟨30,5,true,(284257/500000)⟩, ⟨31,0,true,(159699/1000000)⟩, ⟨32,0,false,(43091/100000)⟩, ⟨32,4,true,(110899/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((95833/500000),(43091/100000)), ((137919/1000000),(468691/1000000)), ((182991/250000),(818751/1000000)), ((509209/1000000),(700157/1000000)), ((110899/200000),(818751/1000000)), ((121387/200000),(865973/1000000)), ((162993/500000),(303271/500000)), ((146179/1000000),(11219/31250)), ((22157/125000),(462237/1000000)), ((621243/1000000),(418471/500000)), ((451961/500000),1), ((66071/250000),(378001/1000000)), ((167873/1000000),(473597/1000000)), ((914317/1000000),1)]
def cutGroup5 : List Cut := [⟨33,0,true,(95833/500000)⟩, ⟨1,1,true,(137919/1000000)⟩, ⟨2,11,true,(66071/250000)⟩, ⟨3,2,true,(182991/250000)⟩, ⟨3,12,true,(167873/1000000)⟩, ⟨3,13,true,(914317/1000000)⟩, ⟨34,5,true,(121387/200000)⟩, ⟨4,12,false,(473597/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((95833/500000),(43091/100000)), ((137919/1000000),(468691/1000000)), ((182991/250000),(196659/250000)), ((152813/250000),(336473/500000)), ((110899/200000),(799667/1000000)), ((121387/200000),(381149/500000)), ((162993/500000),(303271/500000)), ((146179/1000000),(11219/31250)), ((22157/125000),(462237/1000000)), ((621243/1000000),(418471/500000)), ((193193/200000),1), ((66071/250000),(353189/1000000)), ((167873/1000000),(473597/1000000)), ((914317/1000000),1)]
def cutGroup6 : List Cut := [⟨6,2,false,(196659/250000)⟩, ⟨6,3,true,(152813/250000)⟩, ⟨6,10,true,(193193/200000)⟩, ⟨6,11,false,(353189/1000000)⟩, ⟨7,3,false,(336473/500000)⟩, ⟨7,5,false,(817473/1000000)⟩, ⟨35,4,false,(799667/1000000)⟩, ⟨36,5,false,(381149/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((95833/500000),(43091/100000)), ((137919/1000000),(54449/125000)), ((182991/250000),(196659/250000)), ((152813/250000),(336473/500000)), ((110899/200000),(799667/1000000)), ((121387/200000),(37727/50000)), ((162993/500000),(513791/1000000)), ((146179/1000000),(328173/1000000)), ((22157/125000),(191253/500000)), ((621243/1000000),(792731/1000000)), ((193193/200000),1), ((66071/250000),(353189/1000000)), ((167873/1000000),(473597/1000000)), ((28653/31250),1)]
def cutGroup7 : List Cut := [⟨36,13,true,(28653/31250)⟩, ⟨9,6,false,(513791/1000000)⟩, ⟨9,7,false,(328173/1000000)⟩, ⟨10,1,false,(54449/125000)⟩, ⟨12,9,false,(792731/1000000)⟩, ⟨37,8,false,(111461/250000)⟩, ⟨14,8,false,(191253/500000)⟩, ⟨15,5,false,(37727/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((196867/1000000),(43091/100000)), ((137919/1000000),(54449/125000)), ((182991/250000),(196659/250000)), ((152813/250000),(336473/500000)), ((110899/200000),(799667/1000000)), ((152813/250000),(37727/50000)), ((401689/1000000),(513791/1000000)), ((23023/125000),(12503/40000)), ((221109/1000000),(191253/500000)), ((7007/10000),(792731/1000000)), ((193193/200000),1), ((66071/250000),(353189/1000000)), ((167873/1000000),(462139/1000000)), ((28653/31250),1)]
def cutGroup8 : List Cut := [⟨15,9,true,(7007/10000)⟩, ⟨16,7,true,(23023/125000)⟩, ⟨18,0,true,(196867/1000000)⟩, ⟨18,7,false,(12503/40000)⟩, ⟨19,8,true,(221109/1000000)⟩, ⟨19,12,false,(462139/1000000)⟩, ⟨20,6,true,(401689/1000000)⟩, ⟨38,5,true,(152813/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((236673/1000000),(43091/100000)), ((41691/250000),(54449/125000)), ((182991/250000),(772429/1000000)), ((152813/250000),(336473/500000)), ((152813/250000),(772429/1000000)), ((124757/200000),(37727/50000)), ((401689/1000000),(513791/1000000)), ((23023/125000),(12503/40000)), ((221109/1000000),(191253/500000)), ((7007/10000),(792731/1000000)), ((193193/200000),1), ((66071/250000),(162989/500000)), ((167873/1000000),(462139/1000000)), ((28653/31250),1)]
def cutGroup9 : List Cut := [⟨21,4,false,(196659/250000)⟩, ⟨23,2,false,(772429/1000000)⟩, ⟨23,11,false,(162989/500000)⟩, ⟨24,4,false,(772429/1000000)⟩, ⟨27,1,true,(41691/250000)⟩, ⟨39,4,true,(152813/250000)⟩, ⟨30,5,true,(124757/200000)⟩, ⟨31,0,true,(236673/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨40,12,true,(102303/500000)⟩, ⟨32,0,false,(176849/500000)⟩, ⟨32,4,true,(81751/125000)⟩, ⟨33,0,true,(242743/1000000)⟩, ⟨1,1,true,(11357/62500)⟩, ⟨2,0,true,(266251/1000000)⟩, ⟨2,11,true,(148629/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor3.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor3 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  exact coordinate_false p hbox hs hstate32


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmppp
