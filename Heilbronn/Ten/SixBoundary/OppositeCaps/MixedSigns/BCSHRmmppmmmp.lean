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

/-! The scalar contradiction of the BC/SH route Rmmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmmmp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 6, .central true, .hull 2, false, false⟩, ⟨6, .hull 5, .central true, .hull 2, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨134, false, (40710801507/50000000000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨125, true, (69416594339/200000000000)⟩, ⟨249, true, (3575745684747/11000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (1,6,9) true (10469386617/20000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,5,1) true (426847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((426847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (40710801507/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((40710801507/50000000000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,4,5) true (228663182117/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-228663182117/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [[(-1,[45, 579]), (-1,[57, 459]), (1,[59, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,4,7,9⟩
def clause : Clause := [[(-1,[14, 179]), (1,[17, 149]), (-1,[19, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(1,[17, 789]), (-1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(-1,[249, 579]), (1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 1 6 9
def clause : Clause := [[(1,[126, 39]), (-1,[169, 23]), (-1,[269, 13]), (-1,[129, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 5 0 1 7 9
def clause : Clause := [[(-1,[17, 459]), (-1,[179, 45]), (-1,[79, 145]), (1,[19, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 1 0 4 7 9
def clause : Clause := [[(-1,[47, 159]), (1,[479, 15]), (-1,[79, 145]), (-1,[49, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 8 0 1 7 9
def clause : Clause := [[(-1,[17, 589]), (-1,[179, 58]), (-1,[79, 158]), (1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (1,0,2,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,6,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(-1,[27, 179]), (1,[17, 279]), (-1,[79, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 9 5 1 7 8
def clause : Clause := [[(-1,[157, 89]), (-1,[178, 59]), (1,[578, 19]), (-1,[158, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [[(-1,[13, 269]), (-1,[139, 26]), (-1,[19, 236]), (1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 1 0 7 8 9
def clause : Clause := [[(-1,[78, 159]), (1,[789, 15]), (-1,[89, 157]), (-1,[79, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨9,0,2,1,7⟩
def clause : Clause := [[(-1,[29, 179]), (1,[19, 279]), (-1,[79, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(-1,[39, 579]), (1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(1,[57, 149]), (-1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (8,4,5,9,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨9,0,5,7,8⟩
def clause : Clause := [[(1,[59, 789]), (-1,[79, 589]), (-1,[89, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(1,[15, 789]), (-1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 60, 22], ⟨17, false, (48543/200000)⟩⟩, ⟨.polynomial 1, [4, 34, 31], ⟨457, false, (371449/1000000)⟩⟩, ⟨.polynomial 2, [4, 35, 24], ⟨479, false, (169101/500000)⟩⟩, ⟨.polynomial 3, [78, 43, 76, 44, 22], ⟨356, true, (77943/500000)⟩⟩, ⟨.polynomial 4, [63, 47, 60, 48, 15], ⟨138, true, (120633/1000000)⟩⟩, ⟨.polynomial 5, [75, 32, 71, 39, 3], ⟨59, true, (93843/1000000)⟩⟩, ⟨.polynomial 6, [51, 34, 47, 40, 9], ⟨359, true, (22663/200000)⟩⟩, ⟨.polynomial 7, [81, 39, 70, 51, 11], ⟨14, true, (291757/1000000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (291757/1000000)⟩, ⟨359, true, (22663/200000)⟩, ⟨59, true, (93843/1000000)⟩, ⟨138, true, (120633/1000000)⟩, ⟨356, true, (77943/500000)⟩, ⟨479, false, (169101/500000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨17, false, (48543/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 30, 71, 41, 10], ⟨17, true, (101259/1000000)⟩⟩, ⟨.polynomial 9, [63, 39, 60, 42, 12], ⟨127, true, (8667/62500)⟩⟩, ⟨.polynomial 10, [54, 40, 51, 43, 13], ⟨137, true, (81369/500000)⟩⟩, ⟨.polynomial 11, [55, 35, 51, 43, 15], ⟨146, true, (216549/1000000)⟩⟩, ⟨.polynomial 12, [73, 34, 72, 35, 11], ⟨789, true, (142537/1000000)⟩⟩, ⟨.polynomial 13, [65, 40, 59, 47, 10], ⟨259, true, (114961/1000000)⟩⟩, ⟨.polynomial 14, [38, 94, 62, 88, 64, 87, 32], ⟨126, true, (47567/500000)⟩⟩, ⟨.polynomial 15, [60, 79, 51, 88, 56, 84, 21], ⟨56, true, (13681/125000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (13681/125000)⟩, ⟨126, true, (47567/500000)⟩, ⟨259, true, (114961/1000000)⟩, ⟨789, true, (142537/1000000)⟩, ⟨146, true, (216549/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨17, true, (101259/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 76, 48, 88, 58, 7, 20], ⟨47, true, (103123/500000)⟩⟩, ⟨.polynomial 17, [61, 79, 5, 88, 57, 85, 31], ⟨346, true, (11713/100000)⟩⟩, ⟨.polynomial 18, [10, 11, 50, 93, 81, 63, 23], ⟨49, true, (260707/1000000)⟩⟩, ⟨.polynomial 19, [88, 14, 81, 63, 87, 59, 38], ⟨468, true, (15397/125000)⟩⟩, ⟨.polynomial 20, [4, 15, 82, 61, 85, 60, 39], ⟨568, true, (17439/125000)⟩⟩, ⟨.polynomial 21, [48, 95, 81, 62, 15, 10, 25], ⟨57, true, (32891/250000)⟩⟩, ⟨.polynomial 22, [75, 61, 70, 66, 74, 62, 32], ⟨469, true, (153081/1000000)⟩⟩, ⟨.polynomial 23, [55, 96, 86, 5, 4, 63, 39], ⟨369, true, (55631/500000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (55631/500000)⟩, ⟨469, true, (153081/1000000)⟩, ⟨57, true, (32891/250000)⟩, ⟨568, true, (17439/125000)⟩, ⟨468, true, (15397/125000)⟩, ⟨49, true, (260707/1000000)⟩, ⟨346, true, (11713/100000)⟩, ⟨47, true, (103123/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15, 58, 46, 94, 84, 60, 37], ⟨457, true, (71811/500000)⟩⟩, ⟨.polynomial 25, [52, 79, 71, 61, 11, 58, 27], ⟨257, true, (19473/125000)⟩⟩, ⟨.polynomial 26, [101, 58, 93, 68, 100, 60, 31], ⟨49, true, (139899/500000)⟩⟩, ⟨.polynomial 27, [10, 55, 87, 63, 0, 57, 42], ⟨479, true, (111893/1000000)⟩⟩, ⟨.polynomial 28, [19, 54, 50, 93, 88, 57, 41], ⟨578, true, (143011/1000000)⟩⟩, ⟨.polynomial 29, [61, 91, 92, 9, 2, 54, 45], ⟨689, true, (11591/100000)⟩⟩, ⟨.polynomial 30, [109, 52, 84, 90, 107, 2, 46], ⟨279, true, (21851/200000)⟩⟩, ⟨.polynomial 31, [106, 53, 72, 91, 105, 58, 46], ⟨379, true, (49173/250000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (49173/250000)⟩, ⟨279, true, (21851/200000)⟩, ⟨689, true, (11591/100000)⟩, ⟨578, true, (143011/1000000)⟩, ⟨479, true, (111893/1000000)⟩, ⟨49, true, (139899/500000)⟩, ⟨257, true, (19473/125000)⟩, ⟨457, true, (71811/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [77, 54, 68, 0, 76, 59, 37], ⟨479, true, (128431/1000000)⟩⟩, ⟨.polynomial 33, [106, 102, 15], ⟨34, true, (30313/100000)⟩⟩, ⟨.polynomial 34, [103, 96, 14], ⟨48, true, (38647/125000)⟩⟩, ⟨.polynomial 35, [13, 26, 65], ⟨15, true, (325823/1000000)⟩⟩, ⟨.polynomial 36, [20, 98, 15], ⟨58, true, (8549/25000)⟩⟩, ⟨.polynomial 37, [28, 97, 59], ⟨19, true, (287259/1000000)⟩⟩, ⟨.polynomial 38, [96, 86, 14], ⟨239, true, (148631/500000)⟩⟩, ⟨.polynomial 39, [92, 87, 16], ⟨249, true, (339081/1000000)⟩⟩]
def state4 : List Endpoint := [⟨249, true, (339081/1000000)⟩, ⟨239, true, (148631/500000)⟩, ⟨19, true, (287259/1000000)⟩, ⟨58, true, (8549/25000)⟩, ⟨15, true, (325823/1000000)⟩, ⟨48, true, (38647/125000)⟩, ⟨34, true, (30313/100000)⟩, ⟨479, true, (128431/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [14, 30, 70], ⟨125, true, (6054/15625)⟩⟩, ⟨.polynomial 41, [31, 10, 63], ⟨129, true, (340927/1000000)⟩⟩, ⟨.polynomial 42, [91, 90, 12], ⟨289, true, (30191/100000)⟩⟩, ⟨.polynomial 43, [32, 11, 65], ⟨139, true, (45243/100000)⟩⟩, ⟨.polynomial 44, [19, 77, 74], ⟨145, true, (164811/500000)⟩⟩, ⟨.polynomial 45, [78, 12, 67], ⟨149, true, (314431/1000000)⟩⟩, ⟨.polynomial 46, [76, 17, 69], ⟨158, true, (329011/1000000)⟩⟩, ⟨.polynomial 47, [70, 69, 34], ⟨189, true, (328537/1000000)⟩⟩]
def state5 : List Endpoint := [⟨189, true, (328537/1000000)⟩, ⟨158, true, (329011/1000000)⟩, ⟨149, true, (314431/1000000)⟩, ⟨145, true, (164811/500000)⟩, ⟨139, true, (45243/100000)⟩, ⟨289, true, (30191/100000)⟩, ⟨129, true, (340927/1000000)⟩, ⟨125, true, (6054/15625)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨189, true, (328537/1000000)⟩, ⟨158, true, (329011/1000000)⟩, ⟨149, true, (314431/1000000)⟩, ⟨145, true, (164811/500000)⟩, ⟨139, true, (45243/100000)⟩, ⟨289, true, (30191/100000)⟩, ⟨129, true, (340927/1000000)⟩, ⟨125, true, (6054/15625)⟩, ⟨249, true, (339081/1000000)⟩, ⟨239, true, (148631/500000)⟩, ⟨19, true, (287259/1000000)⟩, ⟨58, true, (8549/25000)⟩, ⟨15, true, (325823/1000000)⟩, ⟨48, true, (38647/125000)⟩, ⟨34, true, (30313/100000)⟩, ⟨379, true, (49173/250000)⟩, ⟨279, true, (21851/200000)⟩, ⟨49, true, (139899/500000)⟩, ⟨57, true, (32891/250000)⟩, ⟨346, true, (11713/100000)⟩, ⟨56, true, (13681/125000)⟩, ⟨126, true, (47567/500000)⟩, ⟨259, true, (114961/1000000)⟩, ⟨146, true, (216549/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨17, true, (101259/1000000)⟩, ⟨14, true, (291757/1000000)⟩, ⟨359, true, (22663/200000)⟩, ⟨138, true, (120633/1000000)⟩, ⟨356, true, (77943/500000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨129, false, (6233554662419/11000000000000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨89, false, (54527156287/62500000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 21, 26, 30, 32, 33, 34, 36, 37, 39, 40, 41, 43, 44, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 101, 102, 103, 104, 105, 108, 109, 110, 117, 118, 119, 121, 123, 124, 125, 126, 127, 128] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [10, 32], ⟨16, true, (35067/250000)⟩⟩, ⟨.polynomial 49, [55, 44], ⟨69, true, (162077/1000000)⟩⟩, ⟨.polynomial 50, [1, 32], ⟨67, true, (26747/250000)⟩⟩, ⟨.polynomial 51, [15], ⟨13, true, (325823/1000000)⟩⟩, ⟨.polynomial 52, [7], ⟨134, false, (335189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 24, 88, 91, 17, 72, 8], ⟨156, true, (353131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [57, 25, 89, 92, 16, 10, 8], ⟨169, true, (156083/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 36, 27, 93, 20, 76, 70], ⟨468, true, (66237/500000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (66237/500000)⟩, ⟨169, true, (156083/500000)⟩, ⟨156, true, (353131/1000000)⟩, ⟨134, false, (335189/500000)⟩, ⟨13, true, (325823/1000000)⟩, ⟨67, true, (26747/250000)⟩, ⟨69, true, (162077/1000000)⟩, ⟨16, true, (35067/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 74, 7, 94, 89, 73, 61], ⟨678, true, (30051/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,3, true⟩, [52, 61, 89, 34, 58, 57], ⟨37, false, (120233/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,8, true⟩, [53, 62, 90, 35, 54, 52], ⟨78, false, (1311/2000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [54, 63, 91, 36, 101, 18, 33], ⟨257, true, (18751/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [55, 64, 92, 37, 100, 33, 85], ⟨267, true, (46731/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [56, 65, 93, 38, 27, 83, 81], ⟨347, true, (58419/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [57, 66, 94, 39, 101, 81, 41], ⟨357, true, (295361/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [58, 67, 95, 40, 11, 50], ⟨137, false, (7999/25000)⟩⟩]
def state7 : List Endpoint := [⟨137, false, (7999/25000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨347, true, (58419/200000)⟩, ⟨267, true, (46731/500000)⟩, ⟨257, true, (18751/100000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨678, true, (30051/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [59, 68, 96, 41, 101, 44, 80], ⟨378, true, (49497/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [60, 69, 97, 42, 101, 20, 79], ⟨457, true, (185289/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [61, 70, 98, 43, 35, 20], ⟨479, true, (16113/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [62, 71, 99, 44, 30, 20, 75], ⟨578, true, (198203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 11, 102, 17, 112, 99, 98], ⟨236, true, (119389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,9, false⟩, [61, 87, 42, 0, 30, 25], ⟨369, true, (32107/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [62, 88, 43, 1, 30, 90, 24], ⟨469, true, (4093/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [63, 89, 44, 2, 95, 6, 76], ⟨678, true, (121101/1000000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (121101/1000000)⟩, ⟨469, true, (4093/15625)⟩, ⟨369, true, (32107/250000)⟩, ⟨236, true, (119389/1000000)⟩, ⟨578, true, (198203/1000000)⟩, ⟨479, true, (16113/125000)⟩, ⟨457, true, (185289/1000000)⟩, ⟨378, true, (49497/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [64, 90, 45, 3, 29, 88, 24], ⟨689, true, (167781/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [64, 3, 98, 4, 114, 21, 35], ⟨16, true, (154529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 49, 47, 101, 104, 95, 54], ⟨368, true, (11999/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 50, 48, 102, 64, 60], ⟨169, false, (125153/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [63, 80, 43, 52, 24, 38], ⟨17, true, (22333/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [63, 88, 90, 11, 120, 119, 118], ⟨27, true, (34507/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 89, 91, 12, 44, 117, 26], ⟨37, true, (349009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [65, 90, 92, 13, 102, 67], ⟨357, false, (13611/25000)⟩⟩]
def state9 : List Endpoint := [⟨357, false, (13611/25000)⟩, ⟨37, true, (349009/1000000)⟩, ⟨27, true, (34507/250000)⟩, ⟨17, true, (22333/200000)⟩, ⟨169, false, (125153/250000)⟩, ⟨368, true, (11999/125000)⟩, ⟨16, true, (154529/1000000)⟩, ⟨689, true, (167781/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨357, false, (13611/25000)⟩, ⟨37, true, (349009/1000000)⟩, ⟨27, true, (34507/250000)⟩, ⟨17, true, (22333/200000)⟩, ⟨169, false, (125153/250000)⟩, ⟨368, true, (11999/125000)⟩, ⟨16, true, (154529/1000000)⟩, ⟨689, true, (167781/1000000)⟩, ⟨678, true, (121101/1000000)⟩, ⟨469, true, (4093/15625)⟩, ⟨236, true, (119389/1000000)⟩, ⟨578, true, (198203/1000000)⟩, ⟨479, true, (16113/125000)⟩, ⟨457, true, (185289/1000000)⟩, ⟨137, false, (7999/25000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨347, true, (58419/200000)⟩, ⟨267, true, (46731/500000)⟩, ⟨257, true, (18751/100000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨468, true, (66237/500000)⟩, ⟨169, true, (156083/500000)⟩, ⟨156, true, (353131/1000000)⟩, ⟨134, false, (335189/500000)⟩, ⟨69, true, (162077/1000000)⟩, ⟨139, true, (45243/100000)⟩, ⟨129, true, (340927/1000000)⟩, ⟨34, true, (30313/100000)⟩, ⟨279, true, (21851/200000)⟩, ⟨57, true, (32891/250000)⟩, ⟨346, true, (11713/100000)⟩, ⟨126, true, (47567/500000)⟩, ⟨137, true, (81369/500000)⟩, ⟨14, true, (291757/1000000)⟩, ⟨359, true, (22663/200000)⟩, ⟨356, true, (77943/500000)⟩, ⟨17, false, (48543/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 36, 38, 46, 48, 50, 51, 53, 56, 58, 59, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [40, 62, 64, 13, 31, 36, 67], ⟨367, true, (107517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [41, 63, 65, 14, 69, 36, 42], ⟨379, false, (402461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [42, 64, 66, 15, 67, 41], ⟨479, false, (16689/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [42, 59, 15, 67, 83, 9, 28], ⟨67, true, (24077/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [43, 60, 16, 68, 79, 31], ⟨127, true, (1171/8000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 8,9, true⟩, [44, 61, 17, 69, 68, 43], ⟨789, false, (6698/15625)⟩⟩, ⟨.polynomial 53, [88, 12, 73], ⟨13, true, (340529/1000000)⟩⟩, ⟨.polynomial 54, [87, 86, 28], ⟨48, true, (159237/500000)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (159237/500000)⟩, ⟨13, true, (340529/1000000)⟩, ⟨789, false, (6698/15625)⟩, ⟨127, true, (1171/8000)⟩, ⟨67, true, (24077/200000)⟩, ⟨479, false, (16689/50000)⟩, ⟨379, false, (402461/1000000)⟩, ⟨367, true, (107517/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [14, 87, 66], ⟨18, true, (340529/1000000)⟩⟩, ⟨.polynomial 0, [12, 87, 65], ⟨19, true, (59533/200000)⟩⟩, ⟨.polynomial 56, [6, 89, 18], ⟨78, true, (167243/500000)⟩⟩, ⟨.polynomial 57, [90, 36, 18], ⟨89, true, (211429/500000)⟩⟩, ⟨.polynomial 58, [22, 44, 79], ⟨123, true, (307523/1000000)⟩⟩, ⟨.polynomial 59, [23, 30, 12], ⟨237, true, (20023/62500)⟩⟩, ⟨.polynomial 60, [88, 86, 23], ⟨249, true, (27997/62500)⟩⟩, ⟨.polynomial 61, [33, 10, 77], ⟨125, true, (85377/200000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (85377/200000)⟩, ⟨249, true, (27997/62500)⟩, ⟨237, true, (20023/62500)⟩, ⟨123, true, (307523/1000000)⟩, ⟨89, true, (211429/500000)⟩, ⟨78, true, (167243/500000)⟩, ⟨19, true, (59533/200000)⟩, ⟨18, true, (340529/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [11, 45, 72], ⟨129, true, (34863/100000)⟩⟩, ⟨.polynomial 63, [32, 50, 79], ⟨135, true, (551099/1000000)⟩⟩, ⟨.polynomial 1, [31, 82, 80], ⟨145, true, (371289/1000000)⟩⟩, ⟨.polynomial 2, [83, 31, 75], ⟨149, true, (39363/125000)⟩⟩, ⟨.polynomial 64, [82, 31, 77], ⟨158, true, (384203/1000000)⟩⟩, ⟨.polynomial 65, [108, 4, 106, 6, 64], ⟨29, true, (80887/500000)⟩⟩, ⟨.polynomial 4, [9, 91, 99, 92, 68], ⟨138, true, (125401/1000000)⟩⟩, ⟨.polynomial 66, [9, 92, 100, 39, 69], ⟨378, true, (20479/200000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (20479/200000)⟩, ⟨138, true, (125401/1000000)⟩, ⟨29, true, (80887/500000)⟩, ⟨158, true, (384203/1000000)⟩, ⟨149, true, (39363/125000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨135, true, (551099/1000000)⟩, ⟨129, true, (34863/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [95, 1, 93, 6, 48], ⟨358, true, (5191/50000)⟩⟩, ⟨.polynomial 68, [94, 51, 93, 2, 49], ⟨389, true, (105829/1000000)⟩⟩, ⟨.polynomial 69, [60, 92, 18, 7, 77], ⟨148, true, (105347/500000)⟩⟩, ⟨.polynomial 70, [110, 87, 57, 62, 27], ⟨59, true, (59207/500000)⟩⟩, ⟨.polynomial 7, [21, 8, 18, 98, 69], ⟨14, true, (346327/1000000)⟩⟩, ⟨.polynomial 9, [104, 91, 13, 93, 69], ⟨127, true, (75993/500000)⟩⟩, ⟨.polynomial 10, [100, 92, 12, 94, 70], ⟨137, true, (41443/250000)⟩⟩, ⟨.polynomial 11, [101, 53, 98, 11, 72], ⟨146, true, (12133/50000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (12133/50000)⟩, ⟨137, true, (41443/250000)⟩, ⟨127, true, (75993/500000)⟩, ⟨14, true, (346327/1000000)⟩, ⟨59, true, (59207/500000)⟩, ⟨148, true, (105347/500000)⟩, ⟨389, true, (105829/1000000)⟩, ⟨358, true, (5191/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [96, 11, 5, 94, 72], ⟨178, true, (99247/1000000)⟩⟩, ⟨.polynomial 72, [35, 89, 111, 3, 70], ⟨279, true, (111123/1000000)⟩⟩, ⟨.polynomial 73, [35, 94, 112, 49, 32], ⟨57, true, (148899/1000000)⟩⟩, ⟨.polynomial 74, [36, 91, 113, 4, 33], ⟨17, true, (59477/500000)⟩⟩, ⟨.polynomial 74, [37, 92, 114, 5, 73], ⟨379, true, (98623/500000)⟩⟩, ⟨.polynomial 13, [22, 97, 3, 102, 34], ⟨259, true, (155773/1000000)⟩⟩, ⟨.polynomial 75, [106, 99, 64, 103, 77], ⟨359, true, (12111/100000)⟩⟩, ⟨.polynomial 15, [110, 45, 20, 121, 21, 119, 63], ⟨56, true, (32337/200000)⟩⟩]
def state14 : List Endpoint := [⟨56, true, (32337/200000)⟩, ⟨359, true, (12111/100000)⟩, ⟨259, true, (155773/1000000)⟩, ⟨379, true, (98623/500000)⟩, ⟨17, true, (59477/500000)⟩, ⟨57, true, (148899/1000000)⟩, ⟨279, true, (111123/1000000)⟩, ⟨178, true, (99247/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [111, 31, 21, 121, 22, 32, 64], ⟨58, true, (77527/200000)⟩⟩, ⟨.polynomial 17, [111, 120, 9, 122, 108, 33, 89], ⟨346, true, (125319/1000000)⟩⟩, ⟨.polynomial 77, [24, 121, 65, 123, 109, 1, 90], ⟨356, true, (161301/1000000)⟩⟩, ⟨.polynomial 78, [110, 31, 65, 124, 69, 122, 91], ⟨369, true, (29653/200000)⟩⟩, ⟨.polynomial 79, [111, 32, 49, 34, 21, 69, 96], ⟨168, true, (6739/62500)⟩⟩, ⟨.polynomial 80, [107, 33, 12, 17, 24, 123, 92], ⟨578, true, (101243/500000)⟩⟩, ⟨.polynomial 81, [39, 118, 72, 130, 36, 56, 98], ⟨126, true, (66781/500000)⟩⟩, ⟨.polynomial 25, [107, 122, 13, 28, 9, 111, 86], ⟨257, true, (96117/500000)⟩⟩]
def state15 : List Endpoint := [⟨257, true, (96117/500000)⟩, ⟨126, true, (66781/500000)⟩, ⟨578, true, (101243/500000)⟩, ⟨168, true, (6739/62500)⟩, ⟨369, true, (29653/200000)⟩, ⟨356, true, (161301/1000000)⟩, ⟨346, true, (125319/1000000)⟩, ⟨58, true, (77527/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨257, true, (96117/500000)⟩, ⟨126, true, (66781/500000)⟩, ⟨578, true, (101243/500000)⟩, ⟨168, true, (6739/62500)⟩, ⟨369, true, (29653/200000)⟩, ⟨356, true, (161301/1000000)⟩, ⟨346, true, (125319/1000000)⟩, ⟨58, true, (77527/200000)⟩, ⟨56, true, (32337/200000)⟩, ⟨359, true, (12111/100000)⟩, ⟨259, true, (155773/1000000)⟩, ⟨379, true, (98623/500000)⟩, ⟨17, true, (59477/500000)⟩, ⟨57, true, (148899/1000000)⟩, ⟨146, true, (12133/50000)⟩, ⟨137, true, (41443/250000)⟩, ⟨127, true, (75993/500000)⟩, ⟨14, true, (346327/1000000)⟩, ⟨148, true, (105347/500000)⟩, ⟨389, true, (105829/1000000)⟩, ⟨358, true, (5191/50000)⟩, ⟨378, true, (20479/200000)⟩, ⟨138, true, (125401/1000000)⟩, ⟨29, true, (80887/500000)⟩, ⟨158, true, (384203/1000000)⟩, ⟨149, true, (39363/125000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨135, true, (551099/1000000)⟩, ⟨249, true, (27997/62500)⟩, ⟨237, true, (20023/62500)⟩, ⟨89, true, (211429/500000)⟩, ⟨78, true, (167243/500000)⟩, ⟨48, true, (159237/500000)⟩, ⟨13, true, (340529/1000000)⟩, ⟨789, false, (6698/15625)⟩, ⟨67, true, (24077/200000)⟩, ⟨479, false, (16689/50000)⟩, ⟨37, true, (349009/1000000)⟩, ⟨27, true, (34507/250000)⟩, ⟨169, false, (125153/250000)⟩, ⟨368, true, (11999/125000)⟩, ⟨137, false, (7999/25000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨347, true, (58419/200000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨468, true, (66237/500000)⟩, ⟨169, true, (156083/500000)⟩, ⟨134, false, (335189/500000)⟩, ⟨139, true, (45243/100000)⟩, ⟨34, true, (30313/100000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 36, 37, 40, 41, 42, 44, 45, 49, 50, 52, 53, 62, 63, 64, 67, 68, 69, 70, 72, 74, 76, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [31, 72, 30, 73, 89, 24, 62], ⟨789, true, (2087/12500)⟩⟩, ⟨.polynomial 83, [44, 73, 12, 27, 80, 74, 56], ⟨479, true, (71343/500000)⟩⟩, ⟨.polynomial 84, [52, 75, 84, 14, 96, 77, 43], ⟨45, true, (1487/5000)⟩⟩, ⟨.polynomial 85, [80, 15, 10, 78, 35, 76, 67], ⟨178, true, (27801/250000)⟩⟩, ⟨.polynomial 86, [86, 7, 30, 44, 31, 50, 52], ⟨568, true, (116/625)⟩⟩, ⟨.polynomial 87, [30, 45, 54, 51, 84, 8, 53], ⟨689, true, (42881/250000)⟩⟩, ⟨.polynomial 30, [104, 75, 92, 95, 102, 4, 69], ⟨279, true, (1131/10000)⟩⟩, ⟨.polynomial 31, [101, 76, 34, 96, 40, 78, 69], ⟨379, true, (208351/1000000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (208351/1000000)⟩, ⟨279, true, (1131/10000)⟩, ⟨689, true, (42881/250000)⟩, ⟨568, true, (116/625)⟩, ⟨178, true, (27801/250000)⟩, ⟨45, true, (1487/5000)⟩, ⟨479, true, (71343/500000)⟩, ⟨789, true, (2087/12500)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [90, 77, 34, 0, 89, 79, 63], ⟨479, true, (30953/200000)⟩⟩, ⟨.polynomial 33, [102, 100, 15], ⟨34, true, (311319/1000000)⟩⟩, ⟨.polynomial 35, [23, 22, 83], ⟨15, true, (360853/1000000)⟩⟩, ⟨.polynomial 36, [19, 101, 6], ⟨58, true, (88057/200000)⟩⟩, ⟨.polynomial 37, [24, 101, 81], ⟨19, true, (152477/500000)⟩⟩, ⟨.polynomial 40, [13, 29, 86], ⟨125, true, (21861/50000)⟩⟩, ⟨.polynomial 42, [98, 97, 8], ⟨289, true, (89381/250000)⟩⟩, ⟨.polynomial 88, [57, 30, 88], ⟨135, true, (554133/1000000)⟩⟩]
def state17 : List Endpoint := [⟨135, true, (554133/1000000)⟩, ⟨289, true, (89381/250000)⟩, ⟨125, true, (21861/50000)⟩, ⟨19, true, (152477/500000)⟩, ⟨58, true, (88057/200000)⟩, ⟨15, true, (360853/1000000)⟩, ⟨34, true, (311319/1000000)⟩, ⟨479, true, (30953/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [31, 8, 85], ⟨139, true, (467123/1000000)⟩⟩, ⟨.polynomial 45, [92, 8, 86], ⟨149, true, (68153/200000)⟩⟩, ⟨.polynomial 46, [91, 20, 14], ⟨158, true, (40669/100000)⟩⟩, ⟨.polynomial 47, [15, 88, 18], ⟨189, true, (92791/250000)⟩⟩, ⟨.polynomial 48, [7, 59], ⟨16, true, (77861/500000)⟩⟩, ⟨.polynomial 49, [68, 81], ⟨69, true, (5667/31250)⟩⟩, ⟨.polynomial 51, [11], ⟨13, true, (360853/1000000)⟩⟩, ⟨.polynomial 52, [49], ⟨134, false, (628711/1000000)⟩⟩]
def state18 : List Endpoint := [⟨134, false, (628711/1000000)⟩, ⟨13, true, (360853/1000000)⟩, ⟨69, true, (5667/31250)⟩, ⟨16, true, (77861/500000)⟩, ⟨189, true, (92791/250000)⟩, ⟨158, true, (40669/100000)⟩, ⟨149, true, (68153/200000)⟩, ⟨139, true, (467123/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [92, 30, 115, 117, 13, 8, 50], ⟨156, true, (12101/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [93, 31, 116, 118, 12, 8, 7], ⟨169, true, (330591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 104, 5, 119, 58, 106, 44], ⟨468, true, (143191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [93, 105, 6, 120, 15, 47, 8], ⟨568, true, (197327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 106, 7, 121, 59, 49, 24], ⟨678, true, (34407/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [89, 98, 118, 41, 126, 15, 39], ⟨257, true, (221411/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [90, 99, 119, 42, 125, 31, 113], ⟨267, true, (101799/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [91, 100, 120, 43, 125, 15, 40], ⟨357, true, (304377/1000000)⟩⟩]
def state19 : List Endpoint := [⟨357, true, (304377/1000000)⟩, ⟨267, true, (101799/1000000)⟩, ⟨257, true, (221411/1000000)⟩, ⟨678, true, (34407/250000)⟩, ⟨568, true, (197327/1000000)⟩, ⟨468, true, (143191/1000000)⟩, ⟨169, true, (330591/1000000)⟩, ⟨156, true, (12101/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨357, true, (304377/1000000)⟩, ⟨267, true, (101799/1000000)⟩, ⟨257, true, (221411/1000000)⟩, ⟨678, true, (34407/250000)⟩, ⟨568, true, (197327/1000000)⟩, ⟨468, true, (143191/1000000)⟩, ⟨169, true, (330591/1000000)⟩, ⟨156, true, (12101/31250)⟩, ⟨134, false, (628711/1000000)⟩, ⟨13, true, (360853/1000000)⟩, ⟨69, true, (5667/31250)⟩, ⟨189, true, (92791/250000)⟩, ⟨158, true, (40669/100000)⟩, ⟨149, true, (68153/200000)⟩, ⟨135, true, (554133/1000000)⟩, ⟨289, true, (89381/250000)⟩, ⟨125, true, (21861/50000)⟩, ⟨19, true, (152477/500000)⟩, ⟨58, true, (88057/200000)⟩, ⟨34, true, (311319/1000000)⟩, ⟨479, true, (30953/200000)⟩, ⟨379, true, (208351/1000000)⟩, ⟨279, true, (1131/10000)⟩, ⟨178, true, (27801/250000)⟩, ⟨45, true, (1487/5000)⟩, ⟨126, true, (66781/500000)⟩, ⟨369, true, (29653/200000)⟩, ⟨356, true, (161301/1000000)⟩, ⟨346, true, (125319/1000000)⟩, ⟨56, true, (32337/200000)⟩, ⟨359, true, (12111/100000)⟩, ⟨17, true, (59477/500000)⟩, ⟨146, true, (12133/50000)⟩, ⟨137, true, (41443/250000)⟩, ⟨14, true, (346327/1000000)⟩, ⟨148, true, (105347/500000)⟩, ⟨389, true, (105829/1000000)⟩, ⟨358, true, (5191/50000)⟩, ⟨138, true, (125401/1000000)⟩, ⟨29, true, (80887/500000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨249, true, (27997/62500)⟩, ⟨237, true, (20023/62500)⟩, ⟨48, true, (159237/500000)⟩, ⟨789, false, (6698/15625)⟩, ⟨67, true, (24077/200000)⟩, ⟨479, false, (16689/50000)⟩, ⟨37, true, (349009/1000000)⟩, ⟨27, true, (34507/250000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 33, 36, 37, 38, 40, 41, 44, 46, 47, 49, 50, 51, 52, 54, 55, 58, 60, 61, 64, 66, 67, 68, 69, 70, 76, 77, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [60, 69, 88, 31, 9, 54], ⟨137, false, (312361/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [61, 70, 89, 32, 25, 41, 77], ⟨457, true, (49427/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [62, 71, 90, 33, 45, 37, 76], ⟨478, true, (83721/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [63, 72, 91, 34, 21, 15, 73], ⟨578, true, (236383/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [53, 7, 93, 49, 102, 46, 91], ⟨236, true, (62629/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [63, 83, 30, 0, 46, 84, 18], ⟨469, true, (283841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [64, 84, 31, 1, 21, 42, 17], ⟨689, true, (6091/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [64, 33, 90, 2, 102, 16, 24], ⟨16, true, (40901/250000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (40901/250000)⟩, ⟨689, true, (6091/31250)⟩, ⟨469, true, (283841/1000000)⟩, ⟨236, true, (62629/500000)⟩, ⟨578, true, (236383/1000000)⟩, ⟨478, true, (83721/500000)⟩, ⟨457, true, (49427/250000)⟩, ⟨137, false, (312361/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [65, 34, 91, 3, 56, 55, 96], ⟨67, true, (67413/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 41, 34, 93, 96, 89, 47], ⟨368, true, (24127/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [64, 79, 31, 43, 19, 27], ⟨17, true, (121901/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 84, 86, 9, 30, 104, 20], ⟨37, true, (365857/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [65, 85, 87, 10, 97, 28], ⟨127, true, (15371/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [66, 86, 88, 11, 94, 27], ⟨137, true, (83139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [67, 87, 89, 12, 42, 41, 92], ⟨367, true, (54893/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [68, 88, 90, 13, 95, 52, 53], ⟨378, true, (13287/125000)⟩⟩]
def state21 : List Endpoint := [⟨378, true, (13287/125000)⟩, ⟨367, true, (54893/500000)⟩, ⟨137, true, (83139/500000)⟩, ⟨127, true, (15371/100000)⟩, ⟨37, true, (365857/1000000)⟩, ⟨17, true, (121901/1000000)⟩, ⟨368, true, (24127/250000)⟩, ⟨67, true, (67413/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [69, 89, 91, 14, 95, 46, 70], ⟨379, false, (10029/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [69, 86, 37, 92, 114, 112, 56], ⟨27, true, (691/5000)⟩⟩, ⟨.polynomial 89, [110, 28, 44], ⟨39, true, (422609/1000000)⟩⟩, ⟨.polynomial 54, [109, 108, 24], ⟨48, true, (329191/1000000)⟩⟩, ⟨.polynomial 90, [49, 109, 24], ⟨58, true, (113003/250000)⟩⟩, ⟨.polynomial 0, [10, 109, 90], ⟨19, true, (307901/1000000)⟩⟩, ⟨.polynomial 56, [13, 111, 25], ⟨78, true, (182727/500000)⟩⟩, ⟨.polynomial 57, [112, 33, 16], ⟨89, true, (58657/125000)⟩⟩]
def state22 : List Endpoint := [⟨89, true, (58657/125000)⟩, ⟨78, true, (182727/500000)⟩, ⟨19, true, (307901/1000000)⟩, ⟨58, true, (113003/250000)⟩, ⟨48, true, (329191/1000000)⟩, ⟨39, true, (422609/1000000)⟩, ⟨27, true, (691/5000)⟩, ⟨379, false, (10029/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 58, [19, 49, 102], ⟨123, true, (17591/50000)⟩⟩, ⟨.polynomial 59, [20, 26, 10], ⟨237, true, (336843/1000000)⟩⟩, ⟨.polynomial 60, [110, 109, 20], ⟨249, true, (469841/1000000)⟩⟩, ⟨.polynomial 61, [29, 14, 100], ⟨125, true, (468121/1000000)⟩⟩, ⟨.polynomial 62, [15, 50, 97], ⟨129, true, (35981/100000)⟩⟩, ⟨.polynomial 63, [29, 15, 102], ⟨135, true, (112731/200000)⟩⟩, ⟨.polynomial 91, [16, 51, 99], ⟨139, true, (467629/1000000)⟩⟩, ⟨.polynomial 1, [29, 106, 104], ⟨145, true, (95927/250000)⟩⟩]
def state23 : List Endpoint := [⟨145, true, (95927/250000)⟩, ⟨139, true, (467629/1000000)⟩, ⟨135, true, (112731/200000)⟩, ⟨129, true, (35981/100000)⟩, ⟨125, true, (468121/1000000)⟩, ⟨249, true, (469841/1000000)⟩, ⟨237, true, (336843/1000000)⟩, ⟨123, true, (17591/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨145, true, (95927/250000)⟩, ⟨139, true, (467629/1000000)⟩, ⟨135, true, (112731/200000)⟩, ⟨129, true, (35981/100000)⟩, ⟨125, true, (468121/1000000)⟩, ⟨249, true, (469841/1000000)⟩, ⟨237, true, (336843/1000000)⟩, ⟨123, true, (17591/50000)⟩, ⟨89, true, (58657/125000)⟩, ⟨78, true, (182727/500000)⟩, ⟨19, true, (307901/1000000)⟩, ⟨58, true, (113003/250000)⟩, ⟨48, true, (329191/1000000)⟩, ⟨39, true, (422609/1000000)⟩, ⟨27, true, (691/5000)⟩, ⟨379, false, (10029/25000)⟩, ⟨378, true, (13287/125000)⟩, ⟨367, true, (54893/500000)⟩, ⟨37, true, (365857/1000000)⟩, ⟨368, true, (24127/250000)⟩, ⟨67, true, (67413/500000)⟩, ⟨16, true, (40901/250000)⟩, ⟨236, true, (62629/500000)⟩, ⟨578, true, (236383/1000000)⟩, ⟨478, true, (83721/500000)⟩, ⟨137, false, (312361/1000000)⟩, ⟨357, true, (304377/1000000)⟩, ⟨257, true, (221411/1000000)⟩, ⟨678, true, (34407/250000)⟩, ⟨468, true, (143191/1000000)⟩, ⟨169, true, (330591/1000000)⟩, ⟨156, true, (12101/31250)⟩, ⟨134, false, (628711/1000000)⟩, ⟨13, true, (360853/1000000)⟩, ⟨69, true, (5667/31250)⟩, ⟨149, true, (68153/200000)⟩, ⟨34, true, (311319/1000000)⟩, ⟨479, true, (30953/200000)⟩, ⟨178, true, (27801/250000)⟩, ⟨359, true, (12111/100000)⟩, ⟨14, true, (346327/1000000)⟩, ⟨789, false, (6698/15625)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 40, 41, 42, 45, 51, 52, 55, 62, 66, 76, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [67, 23, 38], ⟨158, true, (440587/1000000)⟩⟩, ⟨.polynomial 65, [91, 4, 89, 6, 51], ⟨29, true, (167777/1000000)⟩⟩, ⟨.polynomial 4, [9, 75, 82, 76, 55], ⟨138, true, (132807/1000000)⟩⟩, ⟨.polynomial 67, [78, 0, 76, 5, 35], ⟨358, true, (57141/500000)⟩⟩, ⟨.polynomial 68, [77, 5, 76, 1, 36], ⟨389, true, (58901/500000)⟩⟩, ⟨.polynomial 69, [45, 75, 17, 5, 63], ⟨148, true, (229741/1000000)⟩⟩, ⟨.polynomial 7, [39, 41, 16, 80, 54], ⟨14, true, (375693/1000000)⟩⟩, ⟨.polynomial 9, [85, 74, 11, 75, 54], ⟨127, true, (31773/200000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (31773/200000)⟩, ⟨14, true, (375693/1000000)⟩, ⟨148, true, (229741/1000000)⟩, ⟨389, true, (58901/500000)⟩, ⟨358, true, (57141/500000)⟩, ⟨138, true, (132807/1000000)⟩, ⟨29, true, (167777/1000000)⟩, ⟨158, true, (440587/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 10, [82, 75, 10, 76, 55], ⟨137, true, (167867/1000000)⟩⟩, ⟨.polynomial 11, [83, 39, 80, 44, 57], ⟨146, true, (257963/1000000)⟩⟩, ⟨.polynomial 74, [28, 73, 91, 1, 25], ⟨17, true, (30933/250000)⟩⟩, ⟨.polynomial 92, [9, 74, 92, 14, 65], ⟨279, true, (7153/62500)⟩⟩, ⟨.polynomial 93, [25, 77, 93, 51, 27], ⟨59, true, (126049/1000000)⟩⟩, ⟨.polynomial 13, [18, 78, 1, 82, 55], ⟨259, true, (81399/500000)⟩⟩, ⟨.polynomial 75, [86, 80, 15, 83, 60], ⟨359, true, (61903/500000)⟩⟩, ⟨.polynomial 15, [90, 36, 15, 100, 17, 98, 47], ⟨56, true, (178207/1000000)⟩⟩]
def state25 : List Endpoint := [⟨56, true, (178207/1000000)⟩, ⟨359, true, (61903/500000)⟩, ⟨259, true, (81399/500000)⟩, ⟨59, true, (126049/1000000)⟩, ⟨279, true, (7153/62500)⟩, ⟨17, true, (30933/250000)⟩, ⟨146, true, (257963/1000000)⟩, ⟨137, true, (167867/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 17, [90, 98, 6, 100, 87, 28, 71], ⟨346, true, (16071/125000)⟩⟩, ⟨.polynomial 77, [19, 99, 48, 101, 88, 28, 72], ⟨356, true, (35033/200000)⟩⟩, ⟨.polynomial 78, [89, 26, 48, 102, 19, 100, 73], ⟨369, true, (9891/62500)⟩⟩, ⟨.polynomial 79, [90, 27, 38, 29, 16, 53, 78], ⟨168, true, (119087/1000000)⟩⟩, ⟨.polynomial 81, [53, 96, 21, 107, 30, 42, 79], ⟨126, true, (70651/500000)⟩⟩, ⟨.polynomial 94, [86, 14, 102, 21, 8, 89, 67], ⟨57, true, (157089/1000000)⟩⟩, ⟨.polynomial 82, [31, 88, 30, 89, 103, 21, 78], ⟨789, true, (93261/500000)⟩⟩, ⟨.polynomial 84, [59, 90, 98, 12, 109, 91, 48], ⟨45, true, (309311/1000000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (309311/1000000)⟩, ⟨789, true, (93261/500000)⟩, ⟨57, true, (157089/1000000)⟩, ⟨126, true, (70651/500000)⟩, ⟨168, true, (119087/1000000)⟩, ⟨369, true, (9891/62500)⟩, ⟨356, true, (35033/200000)⟩, ⟨346, true, (16071/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 85, [94, 13, 35, 92, 36, 91, 82], ⟨178, true, (121969/1000000)⟩⟩, ⟨.polynomial 95, [116, 53, 31, 107, 39, 44, 69], ⟨268, true, (47793/500000)⟩⟩, ⟨.polynomial 86, [101, 6, 26, 45, 28, 55, 58], ⟨568, true, (107493/500000)⟩⟩, ⟨.polynomial 87, [62, 46, 28, 56, 99, 7, 59], ⟨689, true, (101209/500000)⟩⟩, ⟨.polynomial 30, [118, 91, 106, 109, 116, 65, 85], ⟨279, true, (7163/62500)⟩⟩, ⟨.polynomial 31, [115, 92, 31, 110, 62, 94, 85], ⟨379, true, (5329/25000)⟩⟩, ⟨.polynomial 32, [105, 93, 30, 0, 104, 95, 79], ⟨479, true, (159957/1000000)⟩⟩, ⟨.polynomial 33, [116, 114, 14], ⟨34, true, (39321/125000)⟩⟩]
def state27 : List Endpoint := [⟨34, true, (39321/125000)⟩, ⟨479, true, (159957/1000000)⟩, ⟨379, true, (5329/25000)⟩, ⟨279, true, (7163/62500)⟩, ⟨689, true, (101209/500000)⟩, ⟨568, true, (107493/500000)⟩, ⟨268, true, (47793/500000)⟩, ⟨178, true, (121969/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [10, 21, 99], ⟨15, true, (373821/1000000)⟩⟩, ⟨.polynomial 36, [17, 115, 6], ⟨58, true, (486193/1000000)⟩⟩, ⟨.polynomial 37, [23, 115, 97], ⟨19, true, (77433/250000)⟩⟩, ⟨.polynomial 96, [112, 14, 25], ⟨124, true, (98453/200000)⟩⟩, ⟨.polynomial 40, [63, 28, 103], ⟨125, true, (118319/250000)⟩⟩, ⟨.polynomial 41, [29, 8, 100], ⟨129, true, (366473/1000000)⟩⟩, ⟨.polynomial 42, [12, 114, 10], ⟨289, true, (97751/250000)⟩⟩, ⟨.polynomial 88, [65, 30, 106], ⟨135, true, (141311/250000)⟩⟩]
def state28 : List Endpoint := [⟨135, true, (141311/250000)⟩, ⟨289, true, (97751/250000)⟩, ⟨129, true, (366473/1000000)⟩, ⟨125, true, (118319/250000)⟩, ⟨124, true, (98453/200000)⟩, ⟨19, true, (77433/250000)⟩, ⟨58, true, (486193/1000000)⟩, ⟨15, true, (373821/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨135, true, (141311/250000)⟩, ⟨289, true, (97751/250000)⟩, ⟨129, true, (366473/1000000)⟩, ⟨125, true, (118319/250000)⟩, ⟨124, true, (98453/200000)⟩, ⟨19, true, (77433/250000)⟩, ⟨58, true, (486193/1000000)⟩, ⟨15, true, (373821/1000000)⟩, ⟨34, true, (39321/125000)⟩, ⟨479, true, (159957/1000000)⟩, ⟨379, true, (5329/25000)⟩, ⟨178, true, (121969/1000000)⟩, ⟨45, true, (309311/1000000)⟩, ⟨789, true, (93261/500000)⟩, ⟨57, true, (157089/1000000)⟩, ⟨126, true, (70651/500000)⟩, ⟨369, true, (9891/62500)⟩, ⟨356, true, (35033/200000)⟩, ⟨346, true, (16071/125000)⟩, ⟨56, true, (178207/1000000)⟩, ⟨359, true, (61903/500000)⟩, ⟨259, true, (81399/500000)⟩, ⟨17, true, (30933/250000)⟩, ⟨146, true, (257963/1000000)⟩, ⟨137, true, (167867/1000000)⟩, ⟨14, true, (375693/1000000)⟩, ⟨148, true, (229741/1000000)⟩, ⟨389, true, (58901/500000)⟩, ⟨358, true, (57141/500000)⟩, ⟨138, true, (132807/1000000)⟩, ⟨29, true, (167777/1000000)⟩, ⟨145, true, (95927/250000)⟩, ⟨249, true, (469841/1000000)⟩, ⟨237, true, (336843/1000000)⟩, ⟨78, true, (182727/500000)⟩, ⟨48, true, (329191/1000000)⟩, ⟨27, true, (691/5000)⟩, ⟨378, true, (13287/125000)⟩, ⟨367, true, (54893/500000)⟩, ⟨37, true, (365857/1000000)⟩, ⟨67, true, (67413/500000)⟩, ⟨16, true, (40901/250000)⟩, ⟨578, true, (236383/1000000)⟩, ⟨478, true, (83721/500000)⟩, ⟨169, true, (330591/1000000)⟩, ⟨789, false, (6698/15625)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 45, 46, 49, 52, 54, 56, 57, 58, 60, 61, 63, 64, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [24, 10, 66], ⟨139, true, (474027/1000000)⟩⟩, ⟨.polynomial 45, [72, 10, 67], ⟨149, true, (345957/1000000)⟩⟩, ⟨.polynomial 46, [72, 44, 13], ⟨158, true, (56419/125000)⟩⟩, ⟨.polynomial 47, [14, 69, 16], ⟨189, true, (401491/1000000)⟩⟩, ⟨.polynomial 49, [48, 62], ⟨69, true, (12003/62500)⟩⟩, ⟨.polynomial 97, [48, 50], ⟨489, true, (48639/500000)⟩⟩, ⟨.polynomial 51, [13], ⟨13, true, (373821/1000000)⟩⟩, ⟨.polynomial 52, [38], ⟨134, false, (154073/250000)⟩⟩]
def state29 : List Endpoint := [⟨134, false, (154073/250000)⟩, ⟨13, true, (373821/1000000)⟩, ⟨489, true, (48639/500000)⟩, ⟨69, true, (12003/62500)⟩, ⟨189, true, (401491/1000000)⟩, ⟨158, true, (56419/125000)⟩, ⟨149, true, (345957/1000000)⟩, ⟨139, true, (474027/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [73, 26, 93, 95, 15, 8, 39], ⟨156, true, (399889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [74, 27, 94, 96, 14, 8, 7], ⟨169, true, (167849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [73, 84, 51, 97, 16, 38, 7], ⟨568, true, (27247/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 85, 52, 98, 45, 48, 22], ⟨678, true, (36623/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [60, 50, 52, 99, 47, 88, 55], ⟨468, true, (147649/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [71, 79, 96, 35, 104, 16, 34], ⟨257, true, (233209/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [72, 80, 97, 36, 103, 29, 93], ⟨267, true, (51739/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [73, 81, 98, 37, 45, 17], ⟨279, true, (115893/1000000)⟩⟩]
def state30 : List Endpoint := [⟨279, true, (115893/1000000)⟩, ⟨267, true, (51739/500000)⟩, ⟨257, true, (233209/1000000)⟩, ⟨468, true, (147649/1000000)⟩, ⟨678, true, (36623/250000)⟩, ⟨568, true, (27247/125000)⟩, ⟨169, true, (167849/500000)⟩, ⟨156, true, (399889/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [74, 82, 99, 38, 104, 16, 36], ⟨357, true, (154157/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [75, 83, 100, 39, 10, 69], ⟨137, false, (77387/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [76, 84, 101, 40, 30, 49, 90], ⟨457, true, (101493/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [77, 85, 102, 41, 54, 45, 13], ⟨478, true, (176321/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [78, 86, 103, 42, 26, 17, 87], ⟨578, true, (256031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [68, 9, 105, 61, 114, 54, 103], ⟨236, true, (25519/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [78, 96, 37, 0, 54, 97, 20], ⟨469, true, (28849/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [79, 97, 38, 1, 24, 50, 19], ⟨689, true, (214689/1000000)⟩⟩]
def state31 : List Endpoint := [⟨689, true, (214689/1000000)⟩, ⟨469, true, (28849/100000)⟩, ⟨236, true, (25519/200000)⟩, ⟨578, true, (256031/1000000)⟩, ⟨478, true, (176321/1000000)⟩, ⟨457, true, (101493/500000)⟩, ⟨137, false, (77387/250000)⟩, ⟨357, true, (154157/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [79, 40, 103, 2, 114, 17, 29], ⟨16, true, (83387/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [80, 41, 104, 3, 61, 64, 108], ⟨67, true, (13763/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [80, 49, 41, 106, 108, 102, 55], ⟨368, true, (9731/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [79, 93, 37, 51, 20, 32], ⟨17, true, (125737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [79, 98, 99, 9, 36, 116, 21], ⟨37, true, (93143/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [80, 99, 100, 10, 33, 32], ⟨127, true, (80541/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [81, 100, 101, 11, 107, 30], ⟨137, true, (42033/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [82, 101, 102, 12, 49, 48, 105], ⟨367, true, (112641/1000000)⟩⟩]
def state32 : List Endpoint := [⟨367, true, (112641/1000000)⟩, ⟨137, true, (42033/250000)⟩, ⟨127, true, (80541/500000)⟩, ⟨37, true, (93143/250000)⟩, ⟨17, true, (125737/1000000)⟩, ⟨368, true, (9731/100000)⟩, ⟨67, true, (13763/100000)⟩, ⟨16, true, (83387/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨367, true, (112641/1000000)⟩, ⟨137, true, (42033/250000)⟩, ⟨127, true, (80541/500000)⟩, ⟨37, true, (93143/250000)⟩, ⟨17, true, (125737/1000000)⟩, ⟨368, true, (9731/100000)⟩, ⟨67, true, (13763/100000)⟩, ⟨16, true, (83387/500000)⟩, ⟨689, true, (214689/1000000)⟩, ⟨469, true, (28849/100000)⟩, ⟨236, true, (25519/200000)⟩, ⟨578, true, (256031/1000000)⟩, ⟨478, true, (176321/1000000)⟩, ⟨457, true, (101493/500000)⟩, ⟨137, false, (77387/250000)⟩, ⟨357, true, (154157/500000)⟩, ⟨279, true, (115893/1000000)⟩, ⟨267, true, (51739/500000)⟩, ⟨257, true, (233209/1000000)⟩, ⟨468, true, (147649/1000000)⟩, ⟨678, true, (36623/250000)⟩, ⟨568, true, (27247/125000)⟩, ⟨169, true, (167849/500000)⟩, ⟨156, true, (399889/1000000)⟩, ⟨134, false, (154073/250000)⟩, ⟨13, true, (373821/1000000)⟩, ⟨489, true, (48639/500000)⟩, ⟨69, true, (12003/62500)⟩, ⟨149, true, (345957/1000000)⟩, ⟨124, true, (98453/200000)⟩, ⟨34, true, (39321/125000)⟩, ⟨479, true, (159957/1000000)⟩, ⟨379, true, (5329/25000)⟩, ⟨178, true, (121969/1000000)⟩, ⟨57, true, (157089/1000000)⟩, ⟨126, true, (70651/500000)⟩, ⟨369, true, (9891/62500)⟩, ⟨56, true, (178207/1000000)⟩, ⟨359, true, (61903/500000)⟩, ⟨14, true, (375693/1000000)⟩, ⟨358, true, (57141/500000)⟩, ⟨138, true, (132807/1000000)⟩, ⟨29, true, (167777/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 36, 40, 41, 42, 43, 46, 47, 48, 51, 52, 57, 60, 61, 62, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [48, 66, 67, 13, 72, 40, 41], ⟨378, true, (22209/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [49, 67, 68, 14, 72, 39, 50], ⟨379, false, (400711/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [49, 65, 33, 69, 89, 88, 44], ⟨27, true, (27853/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 8,9, true⟩, [50, 66, 34, 70, 29, 49], ⟨789, false, (427913/1000000)⟩⟩, ⟨.polynomial 89, [87, 31, 40], ⟨39, true, (55413/125000)⟩⟩, ⟨.polynomial 54, [86, 85, 24], ⟨48, true, (333649/1000000)⟩⟩, ⟨.polynomial 98, [40, 10, 72], ⟨15, true, (187913/500000)⟩⟩, ⟨.polynomial 90, [44, 87, 28], ⟨58, true, (489183/1000000)⟩⟩]
def state33 : List Endpoint := [⟨58, true, (489183/1000000)⟩, ⟨15, true, (187913/500000)⟩, ⟨48, true, (333649/1000000)⟩, ⟨39, true, (55413/125000)⟩, ⟨789, false, (427913/1000000)⟩, ⟨27, true, (27853/200000)⟩, ⟨379, false, (400711/1000000)⟩, ⟨378, true, (22209/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 0, [12, 87, 71], ⟨19, true, (311737/1000000)⟩⟩, ⟨.polynomial 56, [15, 89, 29], ⟨78, true, (188561/500000)⟩⟩, ⟨.polynomial 57, [90, 37, 18], ⟨89, true, (499737/1000000)⟩⟩, ⟨.polynomial 58, [21, 46, 81], ⟨123, true, (361897/1000000)⟩⟩, ⟨.polynomial 59, [22, 29, 12], ⟨237, true, (171857/500000)⟩⟩, ⟨.polynomial 60, [89, 88, 22], ⟨249, true, (47449/100000)⟩⟩, ⟨.polynomial 61, [32, 16, 80], ⟨125, true, (487291/1000000)⟩⟩, ⟨.polynomial 62, [17, 31, 78], ⟨129, true, (14799/40000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (14799/40000)⟩, ⟨125, true, (487291/1000000)⟩, ⟨249, true, (47449/100000)⟩, ⟨237, true, (171857/500000)⟩, ⟨123, true, (361897/1000000)⟩, ⟨89, true, (499737/1000000)⟩, ⟨78, true, (188561/500000)⟩, ⟨19, true, (311737/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 63, [31, 17, 82], ⟨135, true, (284723/500000)⟩⟩, ⟨.polynomial 91, [18, 49, 80], ⟨139, true, (118573/250000)⟩⟩, ⟨.polynomial 1, [31, 85, 84], ⟨145, true, (194493/500000)⟩⟩, ⟨.polynomial 64, [85, 30, 52], ⟨158, true, (471/1000)⟩⟩, ⟨.polynomial 99, [107, 5, 106, 97, 71], ⟨25, true, (7323/40000)⟩⟩, ⟨.polynomial 65, [108, 5, 107, 7, 72], ⟨29, true, (171583/1000000)⟩⟩, ⟨.polynomial 4, [10, 94, 100, 95, 76], ⟨138, true, (33623/250000)⟩⟩, ⟨.polynomial 67, [97, 0, 95, 6, 47], ⟨358, true, (58929/500000)⟩⟩]
def state35 : List Endpoint := [⟨358, true, (58929/500000)⟩, ⟨138, true, (33623/250000)⟩, ⟨29, true, (171583/1000000)⟩, ⟨25, true, (7323/40000)⟩, ⟨158, true, (471/1000)⟩, ⟨145, true, (194493/500000)⟩, ⟨139, true, (118573/250000)⟩, ⟨135, true, (284723/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 68, [96, 6, 95, 1, 48], ⟨389, true, (121811/1000000)⟩⟩, ⟨.polynomial 69, [64, 94, 19, 6, 83], ⟨148, true, (23873/100000)⟩⟩, ⟨.polynomial 100, [95, 91, 94, 6, 74], ⟨589, true, (94093/1000000)⟩⟩, ⟨.polynomial 7, [52, 55, 18, 100, 76], ⟨14, true, (38737/100000)⟩⟩, ⟨.polynomial 101, [0, 94, 21, 95, 76], ⟨17, true, (5093/40000)⟩⟩, ⟨.polynomial 9, [58, 95, 14, 96, 77], ⟨127, true, (8171/50000)⟩⟩, ⟨.polynomial 10, [103, 96, 13, 97, 78], ⟨137, true, (168833/1000000)⟩⟩, ⟨.polynomial 11, [104, 53, 101, 59, 80], ⟨146, true, (130969/500000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (130969/500000)⟩, ⟨137, true, (168833/1000000)⟩, ⟨127, true, (8171/50000)⟩, ⟨17, true, (5093/40000)⟩, ⟨14, true, (38737/100000)⟩, ⟨589, true, (94093/1000000)⟩, ⟨148, true, (23873/100000)⟩, ⟨389, true, (121811/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 92, [10, 95, 111, 16, 87], ⟨279, true, (58739/500000)⟩⟩, ⟨.polynomial 93, [28, 97, 112, 71, 31], ⟨59, true, (131619/1000000)⟩⟩, ⟨.polynomial 13, [20, 98, 1, 102, 77], ⟨259, true, (82469/500000)⟩⟩, ⟨.polynomial 75, [106, 100, 17, 103, 82], ⟨359, true, (31247/250000)⟩⟩, ⟨.polynomial 15, [110, 43, 17, 119, 19, 117, 60], ⟨56, true, (184221/1000000)⟩⟩, ⟨.polynomial 17, [110, 117, 5, 119, 107, 31, 93], ⟨346, true, (129621/1000000)⟩⟩, ⟨.polynomial 77, [21, 118, 61, 120, 108, 30, 94], ⟨356, true, (18211/100000)⟩⟩, ⟨.polynomial 78, [109, 28, 61, 121, 21, 119, 95], ⟨369, true, (40883/250000)⟩⟩]
def state37 : List Endpoint := [⟨369, true, (40883/250000)⟩, ⟨356, true, (18211/100000)⟩, ⟨346, true, (129621/1000000)⟩, ⟨56, true, (184221/1000000)⟩, ⟨359, true, (31247/250000)⟩, ⟨259, true, (82469/500000)⟩, ⟨59, true, (131619/1000000)⟩, ⟨279, true, (58739/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 79, [110, 29, 45, 31, 17, 67, 99], ⟨168, true, (125443/1000000)⟩⟩, ⟨.polynomial 81, [66, 116, 23, 126, 32, 51, 100], ⟨126, true, (145011/1000000)⟩⟩, ⟨.polynomial 94, [106, 14, 121, 23, 8, 109, 89], ⟨57, true, (80543/500000)⟩⟩, ⟨.polynomial 82, [33, 108, 32, 109, 122, 23, 100], ⟨789, true, (39427/200000)⟩⟩, ⟨.polynomial 84, [74, 110, 118, 15, 128, 111, 58], ⟨45, true, (78699/250000)⟩⟩, ⟨.polynomial 85, [114, 16, 37, 112, 39, 111, 103], ⟨178, true, (2001/15625)⟩⟩, ⟨.polynomial 95, [134, 66, 33, 126, 43, 51, 91], ⟨268, true, (98377/1000000)⟩⟩, ⟨.polynomial 86, [121, 6, 28, 52, 30, 66, 71], ⟨568, true, (28453/125000)⟩⟩]
def state38 : List Endpoint := [⟨568, true, (28453/125000)⟩, ⟨268, true, (98377/1000000)⟩, ⟨178, true, (2001/15625)⟩, ⟨45, true, (78699/250000)⟩, ⟨789, true, (39427/200000)⟩, ⟨57, true, (80543/500000)⟩, ⟨126, true, (145011/1000000)⟩, ⟨168, true, (125443/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨568, true, (28453/125000)⟩, ⟨268, true, (98377/1000000)⟩, ⟨178, true, (2001/15625)⟩, ⟨45, true, (78699/250000)⟩, ⟨789, true, (39427/200000)⟩, ⟨57, true, (80543/500000)⟩, ⟨126, true, (145011/1000000)⟩, ⟨168, true, (125443/1000000)⟩, ⟨369, true, (40883/250000)⟩, ⟨356, true, (18211/100000)⟩, ⟨346, true, (129621/1000000)⟩, ⟨56, true, (184221/1000000)⟩, ⟨359, true, (31247/250000)⟩, ⟨259, true, (82469/500000)⟩, ⟨279, true, (58739/500000)⟩, ⟨146, true, (130969/500000)⟩, ⟨137, true, (168833/1000000)⟩, ⟨127, true, (8171/50000)⟩, ⟨17, true, (5093/40000)⟩, ⟨14, true, (38737/100000)⟩, ⟨589, true, (94093/1000000)⟩, ⟨148, true, (23873/100000)⟩, ⟨389, true, (121811/1000000)⟩, ⟨358, true, (58929/500000)⟩, ⟨138, true, (33623/250000)⟩, ⟨29, true, (171583/1000000)⟩, ⟨25, true, (7323/40000)⟩, ⟨145, true, (194493/500000)⟩, ⟨139, true, (118573/250000)⟩, ⟨135, true, (284723/500000)⟩, ⟨249, true, (47449/100000)⟩, ⟨237, true, (171857/500000)⟩, ⟨78, true, (188561/500000)⟩, ⟨48, true, (333649/1000000)⟩, ⟨789, false, (427913/1000000)⟩, ⟨27, true, (27853/200000)⟩, ⟨378, true, (22209/200000)⟩, ⟨367, true, (112641/1000000)⟩, ⟨37, true, (93143/250000)⟩, ⟨368, true, (9731/100000)⟩, ⟨67, true, (13763/100000)⟩, ⟨16, true, (83387/500000)⟩, ⟨578, true, (256031/1000000)⟩, ⟨478, true, (176321/1000000)⟩, ⟨357, true, (154157/500000)⟩, ⟨257, true, (233209/1000000)⟩, ⟨468, true, (147649/1000000)⟩, ⟨169, true, (167849/500000)⟩, ⟨134, false, (154073/250000)⟩, ⟨13, true, (373821/1000000)⟩, ⟨149, true, (345957/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 35, 38, 42, 44, 45, 47, 48, 51, 53, 54, 55, 59, 60, 63, 66, 67, 70, 72, 73, 76, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 87, [50, 39, 28, 46, 79, 7, 48], ⟨689, true, (215113/1000000)⟩⟩, ⟨.polynomial 31, [93, 72, 30, 88, 50, 73, 66], ⟨379, true, (6747/31250)⟩⟩, ⟨.polynomial 32, [84, 73, 29, 0, 83, 74, 60], ⟨479, true, (6501/40000)⟩⟩, ⟨.polynomial 33, [94, 92, 13], ⟨34, true, (315621/1000000)⟩⟩, ⟨.polynomial 35, [9, 22, 78], ⟨15, true, (381411/1000000)⟩⟩, ⟨.polynomial 36, [16, 93, 5], ⟨58, true, (100969/200000)⟩⟩, ⟨.polynomial 37, [24, 93, 77], ⟨19, true, (12533/40000)⟩⟩, ⟨.polynomial 96, [91, 13, 22], ⟨124, true, (499949/1000000)⟩⟩]
def state39 : List Endpoint := [⟨124, true, (499949/1000000)⟩, ⟨19, true, (12533/40000)⟩, ⟨58, true, (100969/200000)⟩, ⟨15, true, (381411/1000000)⟩, ⟨34, true, (315621/1000000)⟩, ⟨479, true, (6501/40000)⟩, ⟨379, true, (6747/31250)⟩, ⟨689, true, (215113/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [53, 25, 82], ⟨125, true, (489629/1000000)⟩⟩, ⟨.polynomial 41, [26, 23, 80], ⟨129, true, (186949/500000)⟩⟩, ⟨.polynomial 42, [11, 93, 9], ⟨289, true, (40649/100000)⟩⟩, ⟨.polynomial 88, [55, 27, 85], ⟨135, true, (570147/1000000)⟩⟩, ⟨.polynomial 43, [28, 10, 83], ⟨139, true, (477737/1000000)⟩⟩, ⟨.polynomial 45, [88, 10, 84], ⟨149, true, (13941/40000)⟩⟩, ⟨.polynomial 46, [88, 56, 16], ⟨158, true, (95419/200000)⟩⟩, ⟨.polynomial 47, [17, 86, 19], ⟨189, true, (418199/1000000)⟩⟩]
def state40 : List Endpoint := [⟨189, true, (418199/1000000)⟩, ⟨158, true, (95419/200000)⟩, ⟨149, true, (13941/40000)⟩, ⟨139, true, (477737/1000000)⟩, ⟨135, true, (570147/1000000)⟩, ⟨289, true, (40649/100000)⟩, ⟨129, true, (186949/500000)⟩, ⟨125, true, (489629/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [63, 79], ⟨69, true, (39003/200000)⟩⟩, ⟨.polynomial 97, [60, 51], ⟨489, true, (102567/1000000)⟩⟩, ⟨.polynomial 51, [13], ⟨13, true, (381411/1000000)⟩⟩, ⟨.polynomial 52, [46], ⟨134, false, (305507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [90, 30, 109, 111, 15, 8, 47], ⟨156, true, (406831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [91, 31, 110, 112, 14, 8, 7], ⟨169, true, (339173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 100, 63, 113, 54, 58, 24], ⟨678, true, (3049/20000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [76, 60, 63, 114, 56, 103, 66], ⟨468, true, (7549/50000)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (7549/50000)⟩, ⟨678, true, (3049/20000)⟩, ⟨169, true, (339173/1000000)⟩, ⟨156, true, (406831/1000000)⟩, ⟨134, false, (305507/500000)⟩, ⟨13, true, (381411/1000000)⟩, ⟨489, true, (102567/1000000)⟩, ⟨69, true, (39003/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [87, 95, 111, 42, 50, 15, 37], ⟨257, true, (119653/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [88, 96, 112, 43, 118, 31, 108], ⟨267, true, (52141/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [89, 97, 113, 44, 51, 16], ⟨279, true, (118329/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [90, 98, 114, 45, 119, 15, 39], ⟨357, true, (310047/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [91, 99, 115, 46, 9, 85], ⟨137, false, (307901/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [92, 100, 116, 47, 32, 56, 105], ⟨457, true, (205321/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [93, 101, 117, 48, 63, 51, 12], ⟨478, true, (22779/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [94, 102, 118, 49, 25, 16, 51], ⟨578, true, (6657/25000)⟩⟩]
def state42 : List Endpoint := [⟨578, true, (6657/25000)⟩, ⟨478, true, (22779/125000)⟩, ⟨457, true, (205321/1000000)⟩, ⟨137, false, (307901/1000000)⟩, ⟨357, true, (310047/1000000)⟩, ⟨279, true, (118329/1000000)⟩, ⟨267, true, (52141/500000)⟩, ⟨257, true, (119653/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨578, true, (6657/25000)⟩, ⟨478, true, (22779/125000)⟩, ⟨457, true, (205321/1000000)⟩, ⟨137, false, (307901/1000000)⟩, ⟨357, true, (310047/1000000)⟩, ⟨279, true, (118329/1000000)⟩, ⟨267, true, (52141/500000)⟩, ⟨257, true, (119653/500000)⟩, ⟨468, true, (7549/50000)⟩, ⟨678, true, (3049/20000)⟩, ⟨169, true, (339173/1000000)⟩, ⟨156, true, (406831/1000000)⟩, ⟨134, false, (305507/500000)⟩, ⟨13, true, (381411/1000000)⟩, ⟨489, true, (102567/1000000)⟩, ⟨69, true, (39003/200000)⟩, ⟨189, true, (418199/1000000)⟩, ⟨149, true, (13941/40000)⟩, ⟨135, true, (570147/1000000)⟩, ⟨289, true, (40649/100000)⟩, ⟨125, true, (489629/1000000)⟩, ⟨124, true, (499949/1000000)⟩, ⟨19, true, (12533/40000)⟩, ⟨58, true, (100969/200000)⟩, ⟨15, true, (381411/1000000)⟩, ⟨34, true, (315621/1000000)⟩, ⟨479, true, (6501/40000)⟩, ⟨379, true, (6747/31250)⟩, ⟨178, true, (2001/15625)⟩, ⟨57, true, (80543/500000)⟩, ⟨126, true, (145011/1000000)⟩, ⟨369, true, (40883/250000)⟩, ⟨356, true, (18211/100000)⟩, ⟨346, true, (129621/1000000)⟩, ⟨56, true, (184221/1000000)⟩, ⟨359, true, (31247/250000)⟩, ⟨146, true, (130969/500000)⟩, ⟨14, true, (38737/100000)⟩, ⟨589, true, (94093/1000000)⟩, ⟨389, true, (121811/1000000)⟩, ⟨358, true, (58929/500000)⟩, ⟨138, true, (33623/250000)⟩, ⟨29, true, (171583/1000000)⟩, ⟨249, true, (47449/100000)⟩, ⟨237, true, (171857/500000)⟩, ⟨27, true, (27853/200000)⟩, ⟨37, true, (93143/250000)⟩, ⟨67, true, (13763/100000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 34, 37, 38, 40, 41, 42, 43, 44, 47, 51, 52, 54, 55, 56, 57, 62, 63, 67, 70, 72, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [49, 9, 85, 47, 93, 44, 83], ⟨236, true, (12857/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [59, 76, 31, 0, 44, 77, 18], ⟨469, true, (289867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [60, 77, 32, 1, 21, 41, 18], ⟨689, true, (223379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 34, 83, 2, 94, 16, 25], ⟨16, true, (168667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [61, 35, 84, 3, 49, 50, 88], ⟨67, true, (139053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 41, 35, 86, 88, 82, 46], ⟨368, true, (97493/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 77, 78, 8, 31, 95, 19], ⟨37, true, (75221/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [60, 78, 79, 9, 44, 31], ⟨17, true, (128257/1000000)⟩⟩]
def state43 : List Endpoint := [⟨17, true, (128257/1000000)⟩, ⟨37, true, (75221/200000)⟩, ⟨368, true, (97493/1000000)⟩, ⟨67, true, (139053/1000000)⟩, ⟨16, true, (168667/1000000)⟩, ⟨689, true, (223379/1000000)⟩, ⟨469, true, (289867/1000000)⟩, ⟨236, true, (12857/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [61, 79, 80, 10, 29, 28], ⟨127, true, (41273/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [62, 80, 81, 11, 87, 27], ⟨137, true, (3379/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [63, 81, 82, 12, 43, 42, 85], ⟨367, true, (4559/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [64, 82, 83, 13, 88, 51, 52], ⟨378, true, (112429/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [65, 83, 84, 14, 88, 47, 66], ⟨379, false, (400513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [66, 84, 85, 15, 27, 51, 64], ⟨789, false, (106741/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [66, 82, 40, 86, 106, 105, 56], ⟨27, true, (6997/50000)⟩⟩, ⟨.polynomial 89, [103, 30, 46], ⟨39, true, (451547/1000000)⟩⟩]
def state44 : List Endpoint := [⟨39, true, (451547/1000000)⟩, ⟨27, true, (6997/50000)⟩, ⟨789, false, (106741/250000)⟩, ⟨379, false, (400513/1000000)⟩, ⟨378, true, (112429/1000000)⟩, ⟨367, true, (4559/40000)⟩, ⟨137, true, (3379/20000)⟩, ⟨127, true, (41273/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [102, 101, 24], ⟨48, true, (16849/50000)⟩⟩, ⟨.polynomial 98, [46, 9, 88], ⟨15, true, (382343/1000000)⟩⟩, ⟨.polynomial 0, [10, 102, 86], ⟨19, true, (314257/1000000)⟩⟩, ⟨.polynomial 56, [14, 104, 28], ⟨78, true, (384503/1000000)⟩⟩, ⟨.polynomial 57, [105, 35, 17], ⟨89, true, (255697/500000)⟩⟩, ⟨.polynomial 58, [20, 51, 96], ⟨123, true, (366581/1000000)⟩⟩, ⟨.polynomial 59, [21, 28, 11], ⟨237, true, (346827/1000000)⟩⟩, ⟨.polynomial 60, [104, 103, 21], ⟨249, true, (475867/1000000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (475867/1000000)⟩, ⟨237, true, (346827/1000000)⟩, ⟨123, true, (366581/1000000)⟩, ⟨89, true, (255697/500000)⟩, ⟨78, true, (384503/1000000)⟩, ⟨19, true, (314257/1000000)⟩, ⟨15, true, (382343/1000000)⟩, ⟨48, true, (16849/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 61, [31, 15, 95], ⟨125, true, (248699/500000)⟩⟩, ⟨.polynomial 62, [16, 30, 93], ⟨129, true, (376421/1000000)⟩⟩, ⟨.polynomial 63, [30, 16, 97], ⟨135, true, (571997/1000000)⟩⟩, ⟨.polynomial 91, [17, 54, 95], ⟨139, true, (238927/500000)⟩⟩, ⟨.polynomial 1, [30, 100, 99], ⟨145, true, (391321/1000000)⟩⟩, ⟨.polynomial 64, [100, 29, 57], ⟨158, true, (30459/62500)⟩⟩, ⟨.polynomial 99, [122, 5, 121, 112, 86], ⟨25, true, (186359/1000000)⟩⟩, ⟨.polynomial 65, [123, 5, 122, 7, 87], ⟨29, true, (86913/500000)⟩⟩]
def state46 : List Endpoint := [⟨29, true, (86913/500000)⟩, ⟨25, true, (186359/1000000)⟩, ⟨158, true, (30459/62500)⟩, ⟨145, true, (391321/1000000)⟩, ⟨139, true, (238927/500000)⟩, ⟨135, true, (571997/1000000)⟩, ⟨129, true, (376421/1000000)⟩, ⟨125, true, (248699/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨29, true, (86913/500000)⟩, ⟨25, true, (186359/1000000)⟩, ⟨158, true, (30459/62500)⟩, ⟨145, true, (391321/1000000)⟩, ⟨139, true, (238927/500000)⟩, ⟨135, true, (571997/1000000)⟩, ⟨129, true, (376421/1000000)⟩, ⟨125, true, (248699/500000)⟩, ⟨249, true, (475867/1000000)⟩, ⟨237, true, (346827/1000000)⟩, ⟨123, true, (366581/1000000)⟩, ⟨89, true, (255697/500000)⟩, ⟨78, true, (384503/1000000)⟩, ⟨19, true, (314257/1000000)⟩, ⟨15, true, (382343/1000000)⟩, ⟨48, true, (16849/50000)⟩, ⟨39, true, (451547/1000000)⟩, ⟨27, true, (6997/50000)⟩, ⟨789, false, (106741/250000)⟩, ⟨379, false, (400513/1000000)⟩, ⟨378, true, (112429/1000000)⟩, ⟨367, true, (4559/40000)⟩, ⟨37, true, (75221/200000)⟩, ⟨368, true, (97493/1000000)⟩, ⟨67, true, (139053/1000000)⟩, ⟨16, true, (168667/1000000)⟩, ⟨689, true, (223379/1000000)⟩, ⟨236, true, (12857/100000)⟩, ⟨578, true, (6657/25000)⟩, ⟨478, true, (22779/125000)⟩, ⟨137, false, (307901/1000000)⟩, ⟨357, true, (310047/1000000)⟩, ⟨257, true, (119653/500000)⟩, ⟨468, true, (7549/50000)⟩, ⟨678, true, (3049/20000)⟩, ⟨169, true, (339173/1000000)⟩, ⟨156, true, (406831/1000000)⟩, ⟨134, false, (305507/500000)⟩, ⟨13, true, (381411/1000000)⟩, ⟨149, true, (13941/40000)⟩, ⟨124, true, (499949/1000000)⟩, ⟨58, true, (100969/200000)⟩, ⟨34, true, (315621/1000000)⟩, ⟨56, true, (184221/1000000)⟩, ⟨359, true, (31247/250000)⟩, ⟨14, true, (38737/100000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 39, 40, 41, 42, 43, 44, 45, 49, 53, 55, 57, 66, 67, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 4, [10, 75, 81, 76, 57], ⟨138, true, (5411/40000)⟩⟩, ⟨.polynomial 67, [78, 0, 76, 6, 38], ⟨358, true, (29863/250000)⟩⟩, ⟨.polynomial 68, [77, 6, 76, 1, 39], ⟨389, true, (123701/1000000)⟩⟩, ⟨.polynomial 69, [48, 75, 18, 6, 64], ⟨148, true, (121661/500000)⟩⟩, ⟨.polynomial 100, [76, 72, 75, 6, 55], ⟨589, true, (96819/1000000)⟩⟩, ⟨.polynomial 7, [43, 44, 18, 81, 57], ⟨14, true, (98553/250000)⟩⟩, ⟨.polynomial 101, [0, 75, 20, 76, 57], ⟨17, true, (129553/1000000)⟩⟩, ⟨.polynomial 9, [47, 76, 14, 77, 58], ⟨127, true, (166389/1000000)⟩⟩]
def state47 : List Endpoint := [⟨127, true, (166389/1000000)⟩, ⟨17, true, (129553/1000000)⟩, ⟨14, true, (98553/250000)⟩, ⟨589, true, (96819/1000000)⟩, ⟨148, true, (121661/500000)⟩, ⟨389, true, (123701/1000000)⟩, ⟨358, true, (29863/250000)⟩, ⟨138, true, (5411/40000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 10, [84, 77, 13, 78, 59], ⟨137, true, (84629/500000)⟩⟩, ⟨.polynomial 11, [85, 44, 82, 48, 61], ⟨146, true, (264513/1000000)⟩⟩, ⟨.polynomial 92, [10, 76, 92, 16, 68], ⟨279, true, (119363/1000000)⟩⟩, ⟨.polynomial 93, [27, 78, 93, 55, 30], ⟨59, true, (8367/62500)⟩⟩, ⟨.polynomial 13, [20, 79, 1, 83, 58], ⟨259, true, (82923/500000)⟩⟩, ⟨.polynomial 75, [87, 81, 17, 84, 63], ⟨359, true, (6281/50000)⟩⟩, ⟨.polynomial 102, [87, 55, 37, 28, 13, 57, 78], ⟨168, true, (31963/250000)⟩⟩, ⟨.polynomial 15, [92, 40, 18, 101, 20, 99, 52], ⟨56, true, (187009/1000000)⟩⟩]
def state48 : List Endpoint := [⟨56, true, (187009/1000000)⟩, ⟨168, true, (31963/250000)⟩, ⟨359, true, (6281/50000)⟩, ⟨259, true, (82923/500000)⟩, ⟨59, true, (8367/62500)⟩, ⟨279, true, (119363/1000000)⟩, ⟨146, true, (264513/1000000)⟩, ⟨137, true, (84629/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 17, [92, 99, 6, 101, 89, 31, 75], ⟨346, true, (130359/1000000)⟩⟩, ⟨.polynomial 77, [22, 100, 53, 102, 90, 58, 76], ⟨356, true, (741/4000)⟩⟩, ⟨.polynomial 78, [91, 29, 53, 103, 22, 101, 77], ⟨369, true, (82933/500000)⟩⟩, ⟨.polynomial 81, [57, 97, 23, 107, 32, 46, 81], ⟨126, true, (73523/500000)⟩⟩, ⟨.polynomial 94, [87, 14, 102, 23, 8, 90, 70], ⟨57, true, (81557/500000)⟩⟩, ⟨.polynomial 82, [33, 89, 32, 90, 103, 23, 81], ⟨789, true, (20231/100000)⟩⟩, ⟨.polynomial 84, [64, 91, 99, 15, 109, 92, 52], ⟨45, true, (317857/1000000)⟩⟩, ⟨.polynomial 85, [95, 16, 64, 93, 38, 92, 84], ⟨178, true, (32731/250000)⟩⟩]
def state49 : List Endpoint := [⟨178, true, (32731/250000)⟩, ⟨45, true, (317857/1000000)⟩, ⟨789, true, (20231/100000)⟩, ⟨57, true, (81557/500000)⟩, ⟨126, true, (73523/500000)⟩, ⟨369, true, (82933/500000)⟩, ⟨356, true, (741/4000)⟩, ⟨346, true, (130359/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 95, [115, 58, 33, 107, 41, 47, 72], ⟨268, true, (24983/250000)⟩⟩, ⟨.polynomial 86, [102, 10, 28, 48, 30, 58, 62], ⟨568, true, (234391/1000000)⟩⟩, ⟨.polynomial 31, [113, 92, 31, 108, 64, 93, 86], ⟨379, true, (217387/1000000)⟩⟩, ⟨.polynomial 32, [104, 93, 30, 0, 103, 94, 80], ⟨479, true, (40949/250000)⟩⟩, ⟨.polynomial 33, [114, 112, 11], ⟨34, true, (316359/1000000)⟩⟩, ⟨.polynomial 35, [8, 22, 98], ⟨15, true, (385667/1000000)⟩⟩, ⟨.polynomial 36, [14, 113, 4], ⟨58, true, (643/1250)⟩⟩, ⟨.polynomial 37, [24, 113, 97], ⟨19, true, (315553/1000000)⟩⟩]
def state50 : List Endpoint := [⟨19, true, (315553/1000000)⟩, ⟨58, true, (643/1250)⟩, ⟨15, true, (385667/1000000)⟩, ⟨34, true, (316359/1000000)⟩, ⟨479, true, (40949/250000)⟩, ⟨379, true, (217387/1000000)⟩, ⟨568, true, (234391/1000000)⟩, ⟨268, true, (24983/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 96, [111, 12, 22], ⟨124, true, (504559/1000000)⟩⟩, ⟨.polynomial 40, [65, 25, 102], ⟨125, true, (99739/200000)⟩⟩, ⟨.polynomial 41, [26, 23, 100], ⟨129, true, (5918/15625)⟩⟩, ⟨.polynomial 42, [10, 113, 61], ⟨289, true, (416311/1000000)⟩⟩, ⟨.polynomial 88, [67, 27, 105], ⟨135, true, (114461/200000)⟩⟩, ⟨.polynomial 43, [28, 10, 103], ⟨139, true, (95929/200000)⟩⟩, ⟨.polynomial 45, [108, 10, 104], ⟨149, true, (87449/250000)⟩⟩, ⟨.polynomial 46, [108, 67, 15], ⟨158, true, (122551/250000)⟩⟩]
def state51 : List Endpoint := [⟨158, true, (122551/250000)⟩, ⟨149, true, (87449/250000)⟩, ⟨139, true, (95929/200000)⟩, ⟨135, true, (114461/200000)⟩, ⟨289, true, (416311/1000000)⟩, ⟨129, true, (5918/15625)⟩, ⟨125, true, (99739/200000)⟩, ⟨124, true, (504559/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨158, true, (122551/250000)⟩, ⟨149, true, (87449/250000)⟩, ⟨139, true, (95929/200000)⟩, ⟨135, true, (114461/200000)⟩, ⟨289, true, (416311/1000000)⟩, ⟨129, true, (5918/15625)⟩, ⟨125, true, (99739/200000)⟩, ⟨124, true, (504559/1000000)⟩, ⟨19, true, (315553/1000000)⟩, ⟨58, true, (643/1250)⟩, ⟨15, true, (385667/1000000)⟩, ⟨34, true, (316359/1000000)⟩, ⟨479, true, (40949/250000)⟩, ⟨379, true, (217387/1000000)⟩, ⟨178, true, (32731/250000)⟩, ⟨45, true, (317857/1000000)⟩, ⟨789, true, (20231/100000)⟩, ⟨57, true, (81557/500000)⟩, ⟨126, true, (73523/500000)⟩, ⟨369, true, (82933/500000)⟩, ⟨356, true, (741/4000)⟩, ⟨346, true, (130359/1000000)⟩, ⟨56, true, (187009/1000000)⟩, ⟨359, true, (6281/50000)⟩, ⟨259, true, (82923/500000)⟩, ⟨146, true, (264513/1000000)⟩, ⟨17, true, (129553/1000000)⟩, ⟨14, true, (98553/250000)⟩, ⟨589, true, (96819/1000000)⟩, ⟨148, true, (121661/500000)⟩, ⟨389, true, (123701/1000000)⟩, ⟨358, true, (29863/250000)⟩, ⟨138, true, (5411/40000)⟩, ⟨29, true, (86913/500000)⟩, ⟨25, true, (186359/1000000)⟩, ⟨145, true, (391321/1000000)⟩, ⟨249, true, (475867/1000000)⟩, ⟨237, true, (346827/1000000)⟩, ⟨78, true, (384503/1000000)⟩, ⟨48, true, (16849/50000)⟩, ⟨27, true, (6997/50000)⟩, ⟨789, false, (106741/250000)⟩, ⟨378, true, (112429/1000000)⟩, ⟨367, true, (4559/40000)⟩, ⟨37, true, (75221/200000)⟩, ⟨67, true, (139053/1000000)⟩, ⟨16, true, (168667/1000000)⟩, ⟨478, true, (22779/125000)⟩, ⟨169, true, (339173/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 48, 49, 52, 55, 57, 58, 60, 61, 62, 64, 65, 69, 75, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 47, [14, 69, 16], ⟨189, true, (213117/500000)⟩⟩, ⟨.polynomial 49, [49, 62], ⟨69, true, (197033/1000000)⟩⟩, ⟨.polynomial 97, [49, 43], ⟨489, true, (53087/500000)⟩⟩, ⟨.polynomial 51, [13], ⟨13, true, (385667/1000000)⟩⟩, ⟨.polynomial 52, [39], ⟨134, false, (608679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [73, 26, 92, 94, 15, 8, 40], ⟨156, true, (410567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [74, 27, 93, 95, 14, 8, 7], ⟨169, true, (85309/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 83, 53, 96, 45, 49, 21], ⟨678, true, (154927/1000000)⟩⟩]
def state52 : List Endpoint := [⟨678, true, (154927/1000000)⟩, ⟨169, true, (85309/250000)⟩, ⟨156, true, (410567/1000000)⟩, ⟨134, false, (608679/1000000)⟩, ⟨13, true, (385667/1000000)⟩, ⟨489, true, (53087/500000)⟩, ⟨69, true, (197033/1000000)⟩, ⟨189, true, (213117/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [59, 51, 53, 97, 47, 86, 55], ⟨468, true, (7653/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [70, 78, 94, 35, 43, 15, 33], ⟨257, true, (97/400)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [71, 79, 95, 36, 101, 28, 91], ⟨267, true, (26181/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [72, 80, 96, 37, 44, 16], ⟨279, true, (119869/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [73, 81, 97, 38, 102, 15, 35], ⟨357, true, (310873/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [74, 82, 98, 39, 9, 68], ⟨137, false, (153489/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [75, 83, 99, 40, 29, 49, 88], ⟨457, true, (206491/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [76, 84, 100, 41, 54, 44, 12], ⟨478, true, (185993/1000000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (185993/1000000)⟩, ⟨457, true, (206491/1000000)⟩, ⟨137, false, (153489/500000)⟩, ⟨357, true, (310873/1000000)⟩, ⟨279, true, (119869/1000000)⟩, ⟨267, true, (26181/250000)⟩, ⟨257, true, (97/400)⟩, ⟨468, true, (7653/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [77, 85, 101, 42, 25, 16, 44], ⟨578, true, (13637/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [67, 9, 103, 62, 111, 54, 101], ⟨236, true, (32253/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [77, 94, 36, 0, 54, 95, 19], ⟨469, true, (290409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [78, 95, 37, 1, 23, 49, 18], ⟨689, true, (113941/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [78, 39, 101, 2, 112, 16, 28], ⟨16, true, (84869/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [79, 40, 102, 3, 61, 65, 106], ⟨67, true, (69903/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 47, 40, 104, 106, 100, 54], ⟨368, true, (48789/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [77, 95, 96, 8, 34, 113, 19], ⟨37, true, (378161/1000000)⟩⟩]
def state54 : List Endpoint := [⟨37, true, (378161/1000000)⟩, ⟨368, true, (48789/500000)⟩, ⟨67, true, (69903/500000)⟩, ⟨16, true, (84869/500000)⟩, ⟨689, true, (113941/500000)⟩, ⟨469, true, (290409/1000000)⟩, ⟨236, true, (32253/250000)⟩, ⟨578, true, (13637/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [78, 96, 97, 9, 51, 34], ⟨17, true, (32527/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [79, 97, 98, 10, 32, 31], ⟨127, true, (83687/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [80, 98, 99, 11, 105, 29], ⟨137, true, (16931/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [81, 99, 100, 12, 48, 47, 103], ⟨367, true, (57311/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [82, 100, 101, 13, 106, 59, 60], ⟨378, true, (7067/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [83, 101, 102, 14, 106, 52, 84], ⟨379, false, (50051/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [84, 102, 103, 15, 27, 58, 82], ⟨789, false, (425907/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [84, 100, 43, 104, 124, 123, 64], ⟨27, true, (70169/500000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (70169/500000)⟩, ⟨789, false, (425907/1000000)⟩, ⟨379, false, (50051/125000)⟩, ⟨378, true, (7067/62500)⟩, ⟨367, true, (57311/500000)⟩, ⟨137, true, (16931/100000)⟩, ⟨127, true, (83687/500000)⟩, ⟨17, true, (32527/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨27, true, (70169/500000)⟩, ⟨789, false, (425907/1000000)⟩, ⟨379, false, (50051/125000)⟩, ⟨378, true, (7067/62500)⟩, ⟨367, true, (57311/500000)⟩, ⟨137, true, (16931/100000)⟩, ⟨127, true, (83687/500000)⟩, ⟨17, true, (32527/250000)⟩, ⟨37, true, (378161/1000000)⟩, ⟨368, true, (48789/500000)⟩, ⟨67, true, (69903/500000)⟩, ⟨16, true, (84869/500000)⟩, ⟨689, true, (113941/500000)⟩, ⟨469, true, (290409/1000000)⟩, ⟨236, true, (32253/250000)⟩, ⟨578, true, (13637/50000)⟩, ⟨478, true, (185993/1000000)⟩, ⟨457, true, (206491/1000000)⟩, ⟨137, false, (153489/500000)⟩, ⟨357, true, (310873/1000000)⟩, ⟨279, true, (119869/1000000)⟩, ⟨267, true, (26181/250000)⟩, ⟨257, true, (97/400)⟩, ⟨468, true, (7653/50000)⟩, ⟨678, true, (154927/1000000)⟩, ⟨169, true, (85309/250000)⟩, ⟨156, true, (410567/1000000)⟩, ⟨134, false, (608679/1000000)⟩, ⟨13, true, (385667/1000000)⟩, ⟨69, true, (197033/1000000)⟩, ⟨149, true, (87449/250000)⟩, ⟨124, true, (504559/1000000)⟩, ⟨58, true, (643/1250)⟩, ⟨34, true, (316359/1000000)⟩, ⟨379, true, (217387/1000000)⟩, ⟨178, true, (32731/250000)⟩, ⟨57, true, (81557/500000)⟩, ⟨126, true, (73523/500000)⟩, ⟨369, true, (82933/500000)⟩, ⟨56, true, (187009/1000000)⟩, ⟨359, true, (6281/50000)⟩, ⟨14, true, (98553/250000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 39, 41, 43, 45, 46, 49, 50, 51, 54, 55, 59, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 89, [82, 29, 38], ⟨39, true, (455899/1000000)⟩⟩, ⟨.polynomial 54, [81, 80, 24], ⟨48, true, (16953/50000)⟩⟩, ⟨.polynomial 98, [38, 9, 67], ⟨15, true, (193111/500000)⟩⟩, ⟨.polynomial 0, [10, 81, 65], ⟨19, true, (79027/250000)⟩⟩, ⟨.polynomial 56, [14, 83, 28], ⟨78, true, (387733/1000000)⟩⟩, ⟨.polynomial 57, [84, 34, 17], ⟨89, true, (103583/200000)⟩⟩, ⟨.polynomial 58, [20, 43, 75], ⟨123, true, (184529/500000)⟩⟩, ⟨.polynomial 59, [21, 28, 11], ⟨237, true, (174179/500000)⟩⟩]
def state56 : List Endpoint := [⟨237, true, (174179/500000)⟩, ⟨123, true, (184529/500000)⟩, ⟨89, true, (103583/200000)⟩, ⟨78, true, (387733/1000000)⟩, ⟨19, true, (79027/250000)⟩, ⟨15, true, (193111/500000)⟩, ⟨48, true, (16953/50000)⟩, ⟨39, true, (455899/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [83, 82, 21], ⟨249, true, (476409/1000000)⟩⟩, ⟨.polynomial 61, [31, 15, 74], ⟨125, true, (251437/500000)⟩⟩, ⟨.polynomial 62, [16, 30, 72], ⟨129, true, (380243/1000000)⟩⟩, ⟨.polynomial 63, [30, 16, 76], ⟨135, true, (573183/1000000)⟩⟩, ⟨.polynomial 91, [17, 46, 74], ⟨139, true, (479697/1000000)⟩⟩, ⟨.polynomial 1, [30, 79, 78], ⟨145, true, (392491/1000000)⟩⟩, ⟨.polynomial 64, [79, 29, 49], ⟨158, true, (62083/125000)⟩⟩, ⟨.polynomial 99, [101, 5, 100, 91, 65], ⟨25, true, (94069/500000)⟩⟩]
def state57 : List Endpoint := [⟨25, true, (94069/500000)⟩, ⟨158, true, (62083/125000)⟩, ⟨145, true, (392491/1000000)⟩, ⟨139, true, (479697/1000000)⟩, ⟨135, true, (573183/1000000)⟩, ⟨129, true, (380243/1000000)⟩, ⟨125, true, (251437/500000)⟩, ⟨249, true, (476409/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [102, 5, 101, 7, 66], ⟨29, true, (175127/1000000)⟩⟩, ⟨.polynomial 4, [10, 88, 94, 89, 70], ⟨138, true, (135689/1000000)⟩⟩, ⟨.polynomial 67, [91, 0, 89, 6, 45], ⟨358, true, (120191/1000000)⟩⟩, ⟨.polynomial 68, [90, 6, 89, 1, 46], ⟨389, true, (124613/1000000)⟩⟩, ⟨.polynomial 69, [61, 88, 18, 6, 77], ⟨148, true, (245999/1000000)⟩⟩, ⟨.polynomial 100, [89, 85, 88, 6, 68], ⟨589, true, (49187/500000)⟩⟩, ⟨.polynomial 7, [50, 52, 18, 94, 70], ⟨14, true, (398259/1000000)⟩⟩, ⟨.polynomial 101, [0, 88, 20, 89, 70], ⟨17, true, (32719/250000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (32719/250000)⟩, ⟨14, true, (398259/1000000)⟩, ⟨589, true, (49187/500000)⟩, ⟨148, true, (245999/1000000)⟩, ⟨389, true, (124613/1000000)⟩, ⟨358, true, (120191/1000000)⟩, ⟨138, true, (135689/1000000)⟩, ⟨29, true, (175127/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 9, [55, 89, 14, 90, 71], ⟨127, true, (168071/1000000)⟩⟩, ⟨.polynomial 10, [97, 90, 13, 91, 72], ⟨137, true, (10591/62500)⟩⟩, ⟨.polynomial 11, [98, 51, 95, 56, 74], ⟨146, true, (33251/125000)⟩⟩, ⟨.polynomial 92, [10, 89, 105, 16, 81], ⟨279, true, (4819/40000)⟩⟩, ⟨.polynomial 93, [27, 91, 106, 68, 30], ⟨59, true, (27013/200000)⟩⟩, ⟨.polynomial 13, [20, 92, 1, 96, 71], ⟨259, true, (166307/1000000)⟩⟩, ⟨.polynomial 75, [100, 94, 17, 97, 76], ⟨359, true, (125947/1000000)⟩⟩, ⟨.polynomial 102, [100, 63, 40, 28, 13, 70, 91], ⟨168, true, (129907/1000000)⟩⟩]
def state59 : List Endpoint := [⟨168, true, (129907/1000000)⟩, ⟨359, true, (125947/1000000)⟩, ⟨259, true, (166307/1000000)⟩, ⟨59, true, (27013/200000)⟩, ⟨279, true, (4819/40000)⟩, ⟨146, true, (33251/125000)⟩, ⟨137, true, (10591/62500)⟩, ⟨127, true, (168071/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 15, [105, 43, 18, 114, 20, 112, 59], ⟨56, true, (23543/125000)⟩⟩, ⟨.polynomial 17, [105, 112, 6, 114, 102, 31, 88], ⟨346, true, (26161/200000)⟩⟩, ⟨.polynomial 77, [22, 113, 60, 115, 103, 66, 89], ⟨356, true, (93529/500000)⟩⟩, ⟨.polynomial 78, [104, 29, 60, 116, 22, 114, 90], ⟨369, true, (2612/15625)⟩⟩, ⟨.polynomial 81, [64, 110, 23, 120, 32, 50, 94], ⟨126, true, (148201/1000000)⟩⟩, ⟨.polynomial 94, [100, 14, 115, 23, 8, 103, 83], ⟨57, true, (164251/1000000)⟩⟩, ⟨.polynomial 82, [33, 102, 32, 103, 116, 23, 94], ⟨789, true, (205099/1000000)⟩⟩, ⟨.polynomial 84, [72, 104, 112, 15, 122, 105, 57], ⟨45, true, (319667/1000000)⟩⟩]
def state60 : List Endpoint := [⟨45, true, (319667/1000000)⟩, ⟨789, true, (205099/1000000)⟩, ⟨57, true, (164251/1000000)⟩, ⟨126, true, (148201/1000000)⟩, ⟨369, true, (2612/15625)⟩, ⟨356, true, (93529/500000)⟩, ⟨346, true, (26161/200000)⟩, ⟨56, true, (23543/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨45, true, (319667/1000000)⟩, ⟨789, true, (205099/1000000)⟩, ⟨57, true, (164251/1000000)⟩, ⟨126, true, (148201/1000000)⟩, ⟨369, true, (2612/15625)⟩, ⟨356, true, (93529/500000)⟩, ⟨346, true, (26161/200000)⟩, ⟨56, true, (23543/125000)⟩, ⟨168, true, (129907/1000000)⟩, ⟨359, true, (125947/1000000)⟩, ⟨259, true, (166307/1000000)⟩, ⟨279, true, (4819/40000)⟩, ⟨146, true, (33251/125000)⟩, ⟨137, true, (10591/62500)⟩, ⟨127, true, (168071/1000000)⟩, ⟨17, true, (32719/250000)⟩, ⟨14, true, (398259/1000000)⟩, ⟨589, true, (49187/500000)⟩, ⟨148, true, (245999/1000000)⟩, ⟨389, true, (124613/1000000)⟩, ⟨358, true, (120191/1000000)⟩, ⟨138, true, (135689/1000000)⟩, ⟨29, true, (175127/1000000)⟩, ⟨25, true, (94069/500000)⟩, ⟨145, true, (392491/1000000)⟩, ⟨135, true, (573183/1000000)⟩, ⟨249, true, (476409/1000000)⟩, ⟨237, true, (174179/500000)⟩, ⟨78, true, (387733/1000000)⟩, ⟨48, true, (16953/50000)⟩, ⟨27, true, (70169/500000)⟩, ⟨789, false, (425907/1000000)⟩, ⟨378, true, (7067/62500)⟩, ⟨367, true, (57311/500000)⟩, ⟨37, true, (378161/1000000)⟩, ⟨368, true, (48789/500000)⟩, ⟨67, true, (69903/500000)⟩, ⟨16, true, (84869/500000)⟩, ⟨689, true, (113941/500000)⟩, ⟨578, true, (13637/50000)⟩, ⟨478, true, (185993/1000000)⟩, ⟨357, true, (310873/1000000)⟩, ⟨257, true, (97/400)⟩, ⟨468, true, (7653/50000)⟩, ⟨678, true, (154927/1000000)⟩, ⟨169, true, (85309/250000)⟩, ⟨134, false, (608679/1000000)⟩, ⟨13, true, (385667/1000000)⟩, ⟨58, true, (643/1250)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 32, 35, 38, 40, 41, 43, 44, 48, 49, 50, 51, 52, 55, 56, 59, 62, 63, 64, 65, 67, 68, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 85, [75, 15, 48, 73, 29, 72, 64], ⟨178, true, (132671/1000000)⟩⟩, ⟨.polynomial 95, [95, 45, 28, 87, 31, 36, 52], ⟨268, true, (25159/250000)⟩⟩, ⟨.polynomial 86, [82, 10, 26, 37, 27, 45, 48], ⟨568, true, (5957/25000)⟩⟩, ⟨.polynomial 31, [93, 72, 28, 88, 50, 73, 66], ⟨379, true, (218183/1000000)⟩⟩, ⟨.polynomial 32, [84, 73, 28, 0, 83, 74, 60], ⟨479, true, (8223/50000)⟩⟩, ⟨.polynomial 33, [94, 92, 11], ⟨34, true, (63361/200000)⟩⟩, ⟨.polynomial 35, [8, 21, 78], ⟨15, true, (388127/1000000)⟩⟩, ⟨.polynomial 36, [14, 93, 4], ⟨58, true, (64953/125000)⟩⟩]
def state61 : List Endpoint := [⟨58, true, (64953/125000)⟩, ⟨15, true, (388127/1000000)⟩, ⟨34, true, (63361/200000)⟩, ⟨479, true, (8223/50000)⟩, ⟨379, true, (218183/1000000)⟩, ⟨568, true, (5957/25000)⟩, ⟨268, true, (25159/250000)⟩, ⟨178, true, (132671/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 37, [23, 93, 77], ⟨19, true, (79219/250000)⟩⟩, ⟨.polynomial 96, [91, 12, 21], ⟨124, true, (507209/1000000)⟩⟩, ⟨.polynomial 40, [52, 24, 82], ⟨125, true, (503571/1000000)⟩⟩, ⟨.polynomial 41, [25, 22, 80], ⟨129, true, (190773/500000)⟩⟩, ⟨.polynomial 42, [10, 93, 50], ⟨289, true, (210759/500000)⟩⟩, ⟨.polynomial 88, [54, 26, 85], ⟨135, true, (573329/1000000)⟩⟩, ⟨.polynomial 43, [27, 10, 83], ⟨139, true, (480639/1000000)⟩⟩, ⟨.polynomial 45, [88, 10, 84], ⟨149, true, (17523/50000)⟩⟩]
def state62 : List Endpoint := [⟨149, true, (17523/50000)⟩, ⟨139, true, (480639/1000000)⟩, ⟨135, true, (573329/1000000)⟩, ⟨289, true, (210759/500000)⟩, ⟨129, true, (190773/500000)⟩, ⟨125, true, (503571/1000000)⟩, ⟨124, true, (507209/1000000)⟩, ⟨19, true, (79219/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 46, [88, 55, 15], ⟨158, true, (498411/1000000)⟩⟩, ⟨.polynomial 47, [16, 86, 18], ⟨189, true, (43077/100000)⟩⟩, ⟨.polynomial 49, [63, 79], ⟨69, true, (24779/125000)⟩⟩, ⟨.polynomial 97, [59, 50], ⟨489, true, (54279/500000)⟩⟩, ⟨.polynomial 51, [13], ⟨13, true, (388127/1000000)⟩⟩, ⟨.polynomial 52, [45], ⟨134, false, (607509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [90, 28, 109, 111, 15, 8, 46], ⟨156, true, (206337/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [91, 29, 110, 112, 14, 8, 7], ⟨169, true, (342431/1000000)⟩⟩]
def state63 : List Endpoint := [⟨169, true, (342431/1000000)⟩, ⟨156, true, (206337/500000)⟩, ⟨134, false, (607509/1000000)⟩, ⟨13, true, (388127/1000000)⟩, ⟨489, true, (54279/500000)⟩, ⟨69, true, (24779/125000)⟩, ⟨189, true, (43077/100000)⟩, ⟨158, true, (498411/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [90, 100, 61, 113, 52, 56, 23], ⟨678, true, (156109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [76, 58, 61, 114, 54, 103, 65], ⟨468, true, (154301/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [87, 95, 111, 41, 49, 15, 36], ⟨257, true, (61051/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [88, 96, 112, 42, 118, 30, 108], ⟨267, true, (52487/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [89, 97, 113, 43, 50, 16], ⟨279, true, (120757/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [90, 98, 114, 44, 119, 15, 38], ⟨357, true, (3891/12500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [91, 99, 115, 45, 9, 85], ⟨137, false, (61289/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [92, 100, 116, 46, 31, 55, 105], ⟨457, true, (103569/500000)⟩⟩]
def state64 : List Endpoint := [⟨457, true, (103569/500000)⟩, ⟨137, false, (61289/200000)⟩, ⟨357, true, (3891/12500)⟩, ⟨279, true, (120757/1000000)⟩, ⟨267, true, (52487/500000)⟩, ⟨257, true, (61051/250000)⟩, ⟨468, true, (154301/1000000)⟩, ⟨678, true, (156109/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [93, 101, 117, 47, 61, 50, 12], ⟨478, true, (1507/8000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [94, 102, 118, 48, 25, 16, 50], ⟨578, true, (276533/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [84, 9, 120, 70, 128, 61, 118], ⟨236, true, (129229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [94, 111, 38, 0, 61, 112, 19], ⟨469, true, (36333/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [95, 112, 39, 1, 23, 55, 18], ⟨689, true, (115131/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [95, 41, 118, 2, 129, 16, 28], ⟨16, true, (10647/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [96, 42, 119, 3, 68, 72, 123], ⟨67, true, (140243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [96, 51, 42, 121, 123, 117, 60], ⟨368, true, (48811/500000)⟩⟩]
def state65 : List Endpoint := [⟨368, true, (48811/500000)⟩, ⟨67, true, (140243/1000000)⟩, ⟨16, true, (10647/62500)⟩, ⟨689, true, (115131/500000)⟩, ⟨469, true, (36333/125000)⟩, ⟨236, true, (129229/1000000)⟩, ⟨578, true, (276533/1000000)⟩, ⟨478, true, (1507/8000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨368, true, (48811/500000)⟩, ⟨67, true, (140243/1000000)⟩, ⟨16, true, (10647/62500)⟩, ⟨689, true, (115131/500000)⟩, ⟨469, true, (36333/125000)⟩, ⟨236, true, (129229/1000000)⟩, ⟨578, true, (276533/1000000)⟩, ⟨478, true, (1507/8000)⟩, ⟨457, true, (103569/500000)⟩, ⟨137, false, (61289/200000)⟩, ⟨357, true, (3891/12500)⟩, ⟨279, true, (120757/1000000)⟩, ⟨267, true, (52487/500000)⟩, ⟨257, true, (61051/250000)⟩, ⟨468, true, (154301/1000000)⟩, ⟨678, true, (156109/1000000)⟩, ⟨169, true, (342431/1000000)⟩, ⟨156, true, (206337/500000)⟩, ⟨134, false, (607509/1000000)⟩, ⟨13, true, (388127/1000000)⟩, ⟨489, true, (54279/500000)⟩, ⟨69, true, (24779/125000)⟩, ⟨149, true, (17523/50000)⟩, ⟨135, true, (573329/1000000)⟩, ⟨125, true, (503571/1000000)⟩, ⟨124, true, (507209/1000000)⟩, ⟨58, true, (64953/125000)⟩, ⟨15, true, (388127/1000000)⟩, ⟨34, true, (63361/200000)⟩, ⟨479, true, (8223/50000)⟩, ⟨379, true, (218183/1000000)⟩, ⟨178, true, (132671/1000000)⟩, ⟨57, true, (164251/1000000)⟩, ⟨126, true, (148201/1000000)⟩, ⟨356, true, (93529/500000)⟩, ⟨346, true, (26161/200000)⟩, ⟨56, true, (23543/125000)⟩, ⟨168, true, (129907/1000000)⟩, ⟨14, true, (398259/1000000)⟩, ⟨589, true, (49187/500000)⟩, ⟨358, true, (120191/1000000)⟩, ⟨138, true, (135689/1000000)⟩, ⟨29, true, (175127/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 29, 30, 32, 33, 34, 35, 36, 39, 42, 43, 45, 46, 47, 48, 56, 57, 60, 61, 62, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 66, 67, 8, 28, 84, 19], ⟨37, true, (379361/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [49, 67, 68, 9, 39, 28], ⟨17, true, (65597/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [50, 68, 69, 10, 27, 26], ⟨127, true, (16863/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [51, 69, 70, 11, 76, 26], ⟨137, true, (169481/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [52, 70, 71, 12, 39, 38, 74], ⟨367, true, (57499/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [53, 71, 72, 13, 77, 45, 46], ⟨378, true, (56699/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [54, 72, 73, 14, 26, 45, 52], ⟨789, false, (1701/4000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [54, 70, 36, 74, 94, 93, 49], ⟨27, true, (140569/1000000)⟩⟩]
def state66 : List Endpoint := [⟨27, true, (140569/1000000)⟩, ⟨789, false, (1701/4000)⟩, ⟨378, true, (56699/500000)⟩, ⟨367, true, (57499/500000)⟩, ⟨137, true, (169481/1000000)⟩, ⟨127, true, (16863/100000)⟩, ⟨17, true, (65597/500000)⟩, ⟨37, true, (379361/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 54, [89, 88, 22], ⟨48, true, (340301/1000000)⟩⟩, ⟨.polynomial 98, [41, 7, 75], ⟨15, true, (77689/200000)⟩⟩, ⟨.polynomial 55, [12, 90, 47], ⟨18, true, (393259/1000000)⟩⟩, ⟨.polynomial 0, [9, 90, 74], ⟨19, true, (158597/500000)⟩⟩, ⟨.polynomial 56, [13, 92, 27], ⟨78, true, (48669/125000)⟩⟩, ⟨.polynomial 57, [93, 34, 16], ⟨89, true, (260747/500000)⟩⟩, ⟨.polynomial 58, [19, 47, 84], ⟨123, true, (37043/100000)⟩⟩, ⟨.polynomial 59, [20, 27, 10], ⟨237, true, (349201/1000000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (349201/1000000)⟩, ⟨123, true, (37043/100000)⟩, ⟨89, true, (260747/500000)⟩, ⟨78, true, (48669/125000)⟩, ⟨19, true, (158597/500000)⟩, ⟨18, true, (393259/1000000)⟩, ⟨15, true, (77689/200000)⟩, ⟨48, true, (340301/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 60, [92, 91, 20], ⟨249, true, (59583/125000)⟩⟩, ⟨.polynomial 61, [30, 14, 83], ⟨125, true, (252917/500000)⟩⟩, ⟨.polynomial 62, [15, 29, 81], ⟨129, true, (382387/1000000)⟩⟩, ⟨.polynomial 63, [29, 15, 85], ⟨135, true, (573761/1000000)⟩⟩, ⟨.polynomial 91, [16, 50, 83], ⟨139, true, (60083/125000)⟩⟩, ⟨.polynomial 1, [29, 88, 87], ⟨145, true, (196569/500000)⟩⟩, ⟨.polynomial 64, [88, 28, 53], ⟨158, true, (125551/250000)⟩⟩, ⟨.polynomial 99, [110, 5, 109, 100, 74], ⟨25, true, (1891/10000)⟩⟩]
def state68 : List Endpoint := [⟨25, true, (1891/10000)⟩, ⟨158, true, (125551/250000)⟩, ⟨145, true, (196569/500000)⟩, ⟨139, true, (60083/125000)⟩, ⟨135, true, (573761/1000000)⟩, ⟨129, true, (382387/1000000)⟩, ⟨125, true, (252917/500000)⟩, ⟨249, true, (59583/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 65, [111, 5, 110, 7, 75], ⟨29, true, (175851/1000000)⟩⟩, ⟨.polynomial 4, [10, 97, 103, 98, 79], ⟨138, true, (67959/500000)⟩⟩, ⟨.polynomial 67, [100, 0, 98, 6, 44], ⟨358, true, (60283/500000)⟩⟩, ⟨.polynomial 68, [99, 6, 98, 1, 45], ⟨389, true, (3909/31250)⟩⟩, ⟨.polynomial 69, [66, 97, 19, 6, 86], ⟨148, true, (24757/100000)⟩⟩, ⟨.polynomial 100, [98, 94, 97, 6, 77], ⟨589, true, (49649/500000)⟩⟩, ⟨.polynomial 7, [49, 52, 18, 103, 79], ⟨14, true, (6259/15625)⟩⟩, ⟨.polynomial 101, [0, 97, 21, 98, 79], ⟨17, true, (131633/1000000)⟩⟩]
def state69 : List Endpoint := [⟨17, true, (131633/1000000)⟩, ⟨14, true, (6259/15625)⟩, ⟨589, true, (49649/500000)⟩, ⟨148, true, (24757/100000)⟩, ⟨389, true, (3909/31250)⟩, ⟨358, true, (60283/500000)⟩, ⟨138, true, (67959/500000)⟩, ⟨29, true, (175851/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 9, [57, 98, 14, 99, 80], ⟨127, true, (169007/1000000)⟩⟩, ⟨.polynomial 10, [106, 99, 13, 100, 81], ⟨137, true, (169553/1000000)⟩⟩, ⟨.polynomial 11, [107, 50, 104, 56, 83], ⟨146, true, (16679/62500)⟩⟩, ⟨.polynomial 92, [10, 98, 114, 16, 90], ⟨279, true, (121097/1000000)⟩⟩, ⟨.polynomial 103, [115, 6, 22, 100, 29], ⟨59, true, (33941/250000)⟩⟩, ⟨.polynomial 13, [20, 101, 1, 105, 80], ⟨259, true, (20819/125000)⟩⟩, ⟨.polynomial 75, [109, 103, 17, 106, 85], ⟨359, true, (126119/1000000)⟩⟩, ⟨.polynomial 102, [109, 65, 39, 29, 13, 75, 100], ⟨168, true, (131013/1000000)⟩⟩]
def state70 : List Endpoint := [⟨168, true, (131013/1000000)⟩, ⟨359, true, (126119/1000000)⟩, ⟨259, true, (20819/125000)⟩, ⟨59, true, (33941/250000)⟩, ⟨279, true, (121097/1000000)⟩, ⟨146, true, (16679/62500)⟩, ⟨137, true, (169553/1000000)⟩, ⟨127, true, (169007/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨168, true, (131013/1000000)⟩, ⟨359, true, (126119/1000000)⟩, ⟨259, true, (20819/125000)⟩, ⟨59, true, (33941/250000)⟩, ⟨279, true, (121097/1000000)⟩, ⟨146, true, (16679/62500)⟩, ⟨137, true, (169553/1000000)⟩, ⟨127, true, (169007/1000000)⟩, ⟨17, true, (131633/1000000)⟩, ⟨14, true, (6259/15625)⟩, ⟨589, true, (49649/500000)⟩, ⟨148, true, (24757/100000)⟩, ⟨389, true, (3909/31250)⟩, ⟨358, true, (60283/500000)⟩, ⟨138, true, (67959/500000)⟩, ⟨29, true, (175851/1000000)⟩, ⟨25, true, (1891/10000)⟩, ⟨158, true, (125551/250000)⟩, ⟨145, true, (196569/500000)⟩, ⟨139, true, (60083/125000)⟩, ⟨135, true, (573761/1000000)⟩, ⟨249, true, (59583/125000)⟩, ⟨237, true, (349201/1000000)⟩, ⟨89, true, (260747/500000)⟩, ⟨78, true, (48669/125000)⟩, ⟨19, true, (158597/500000)⟩, ⟨18, true, (393259/1000000)⟩, ⟨48, true, (340301/1000000)⟩, ⟨27, true, (140569/1000000)⟩, ⟨789, false, (1701/4000)⟩, ⟨378, true, (56699/500000)⟩, ⟨367, true, (57499/500000)⟩, ⟨37, true, (379361/1000000)⟩, ⟨368, true, (48811/500000)⟩, ⟨67, true, (140243/1000000)⟩, ⟨16, true, (10647/62500)⟩, ⟨689, true, (115131/500000)⟩, ⟨236, true, (129229/1000000)⟩, ⟨578, true, (276533/1000000)⟩, ⟨478, true, (1507/8000)⟩, ⟨137, false, (61289/200000)⟩, ⟨357, true, (3891/12500)⟩, ⟨257, true, (61051/250000)⟩, ⟨468, true, (154301/1000000)⟩, ⟨678, true, (156109/1000000)⟩, ⟨169, true, (342431/1000000)⟩, ⟨156, true, (206337/500000)⟩, ⟨134, false, (607509/1000000)⟩, ⟨13, true, (388127/1000000)⟩, ⟨58, true, (64953/125000)⟩, ⟨34, true, (63361/200000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 39, 40, 41, 42, 43, 45, 46, 47, 49, 50, 53, 54, 55, 56, 57, 58, 59, 66, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 15, [82, 35, 18, 91, 20, 89, 47], ⟨56, true, (94521/500000)⟩⟩, ⟨.polynomial 17, [82, 89, 6, 91, 79, 28, 65], ⟨346, true, (131067/1000000)⟩⟩, ⟨.polynomial 77, [22, 90, 48, 92, 80, 51, 66], ⟨356, true, (94023/500000)⟩⟩, ⟨.polynomial 78, [81, 26, 48, 93, 22, 91, 67], ⟨369, true, (41971/250000)⟩⟩, ⟨.polynomial 81, [52, 87, 23, 97, 29, 41, 71], ⟨126, true, (29769/200000)⟩⟩, ⟨.polynomial 94, [77, 14, 92, 23, 8, 80, 60], ⟨57, true, (164901/1000000)⟩⟩, ⟨.polynomial 84, [56, 80, 88, 14, 98, 81, 46], ⟨45, true, (4009/12500)⟩⟩, ⟨.polynomial 85, [84, 15, 56, 82, 34, 81, 73], ⟨178, true, (33411/250000)⟩⟩]
def state71 : List Endpoint := [⟨178, true, (33411/250000)⟩, ⟨45, true, (4009/12500)⟩, ⟨57, true, (164901/1000000)⟩, ⟨126, true, (29769/200000)⟩, ⟨369, true, (41971/250000)⟩, ⟨356, true, (94023/500000)⟩, ⟨346, true, (131067/1000000)⟩, ⟨56, true, (94521/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 95, [104, 52, 30, 96, 36, 41, 61], ⟨268, true, (100997/1000000)⟩⟩, ⟨.polynomial 86, [91, 9, 27, 42, 29, 52, 56], ⟨568, true, (48091/200000)⟩⟩, ⟨.polynomial 31, [102, 81, 30, 97, 58, 82, 75], ⟨379, true, (218627/1000000)⟩⟩, ⟨.polynomial 104, [28, 98, 37, 83, 60, 82, 76], ⟨789, true, (206967/1000000)⟩⟩, ⟨.polynomial 32, [94, 83, 30, 1, 93, 84, 70], ⟨479, true, (164829/1000000)⟩⟩, ⟨.polynomial 33, [104, 102, 11], ⟨34, true, (317067/1000000)⟩⟩, ⟨.polynomial 35, [8, 22, 88], ⟨15, true, (194767/500000)⟩⟩, ⟨.polynomial 36, [14, 103, 5], ⟨58, true, (522497/1000000)⟩⟩]
def state72 : List Endpoint := [⟨58, true, (522497/1000000)⟩, ⟨15, true, (194767/500000)⟩, ⟨34, true, (317067/1000000)⟩, ⟨479, true, (164829/1000000)⟩, ⟨789, true, (206967/1000000)⟩, ⟨379, true, (218627/1000000)⟩, ⟨568, true, (48091/200000)⟩, ⟨268, true, (100997/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 105, [51, 104, 16], ⟨18, true, (78873/200000)⟩⟩, ⟨.polynomial 37, [25, 104, 88], ⟨19, true, (317633/1000000)⟩⟩, ⟨.polynomial 96, [102, 13, 23], ⟨124, true, (508709/1000000)⟩⟩, ⟨.polynomial 40, [61, 26, 93], ⟨125, true, (506211/1000000)⟩⟩, ⟨.polynomial 41, [27, 24, 91], ⟨129, true, (5986/15625)⟩⟩, ⟨.polynomial 42, [12, 104, 57], ⟨289, true, (424259/1000000)⟩⟩, ⟨.polynomial 88, [63, 28, 96], ⟨135, true, (573833/1000000)⟩⟩, ⟨.polynomial 43, [29, 12, 94], ⟨139, true, (24059/50000)⟩⟩]
def state73 : List Endpoint := [⟨139, true, (24059/50000)⟩, ⟨135, true, (573833/1000000)⟩, ⟨289, true, (424259/1000000)⟩, ⟨129, true, (5986/15625)⟩, ⟨125, true, (506211/1000000)⟩, ⟨124, true, (508709/1000000)⟩, ⟨19, true, (317633/1000000)⟩, ⟨18, true, (78873/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 45, [99, 11, 95], ⟨149, true, (350829/1000000)⟩⟩, ⟨.polynomial 46, [99, 63, 17], ⟨158, true, (503177/1000000)⟩⟩, ⟨.polynomial 47, [18, 97, 14], ⟨189, true, (433611/1000000)⟩⟩, ⟨.polynomial 49, [72, 90], ⟨69, true, (99463/500000)⟩⟩, ⟨.polynomial 97, [67, 57], ⟨489, true, (110069/1000000)⟩⟩, ⟨.polynomial 51, [14], ⟨13, true, (194767/500000)⟩⟩, ⟨.polynomial 52, [48], ⟨134, false, (303431/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [101, 29, 120, 122, 16, 8, 49], ⟨156, true, (206933/500000)⟩⟩]
def state74 : List Endpoint := [⟨156, true, (206933/500000)⟩, ⟨134, false, (303431/500000)⟩, ⟨13, true, (194767/500000)⟩, ⟨489, true, (110069/1000000)⟩, ⟨69, true, (99463/500000)⟩, ⟨189, true, (433611/1000000)⟩, ⟨158, true, (503177/1000000)⟩, ⟨149, true, (350829/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [102, 30, 121, 123, 14, 8, 7], ⟨169, true, (343109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [101, 111, 68, 124, 57, 63, 25], ⟨678, true, (156719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [87, 65, 68, 125, 61, 114, 73], ⟨468, true, (155061/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [98, 106, 122, 43, 51, 15, 37], ⟨257, true, (61281/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [99, 107, 123, 44, 129, 31, 119], ⟨267, true, (52557/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [100, 108, 124, 45, 52, 16], ⟨279, true, (30313/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [101, 109, 125, 46, 130, 15, 39], ⟨357, true, (311487/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [102, 110, 126, 47, 9, 96], ⟨137, false, (306139/1000000)⟩⟩]
def state75 : List Endpoint := [⟨137, false, (306139/1000000)⟩, ⟨357, true, (311487/1000000)⟩, ⟨279, true, (30313/250000)⟩, ⟨267, true, (52557/500000)⟩, ⟨257, true, (61281/250000)⟩, ⟨468, true, (155061/1000000)⟩, ⟨678, true, (156719/1000000)⟩, ⟨169, true, (343109/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨137, false, (306139/1000000)⟩, ⟨357, true, (311487/1000000)⟩, ⟨279, true, (30313/250000)⟩, ⟨267, true, (52557/500000)⟩, ⟨257, true, (61281/250000)⟩, ⟨468, true, (155061/1000000)⟩, ⟨678, true, (156719/1000000)⟩, ⟨169, true, (343109/1000000)⟩, ⟨156, true, (206933/500000)⟩, ⟨134, false, (303431/500000)⟩, ⟨13, true, (194767/500000)⟩, ⟨489, true, (110069/1000000)⟩, ⟨69, true, (99463/500000)⟩, ⟨189, true, (433611/1000000)⟩, ⟨158, true, (503177/1000000)⟩, ⟨149, true, (350829/1000000)⟩, ⟨135, true, (573833/1000000)⟩, ⟨289, true, (424259/1000000)⟩, ⟨125, true, (506211/1000000)⟩, ⟨124, true, (508709/1000000)⟩, ⟨19, true, (317633/1000000)⟩, ⟨18, true, (78873/200000)⟩, ⟨58, true, (522497/1000000)⟩, ⟨15, true, (194767/500000)⟩, ⟨34, true, (317067/1000000)⟩, ⟨479, true, (164829/1000000)⟩, ⟨379, true, (218627/1000000)⟩, ⟨178, true, (33411/250000)⟩, ⟨45, true, (4009/12500)⟩, ⟨57, true, (164901/1000000)⟩, ⟨126, true, (29769/200000)⟩, ⟨369, true, (41971/250000)⟩, ⟨356, true, (94023/500000)⟩, ⟨346, true, (131067/1000000)⟩, ⟨56, true, (94521/500000)⟩, ⟨168, true, (131013/1000000)⟩, ⟨146, true, (16679/62500)⟩, ⟨17, true, (131633/1000000)⟩, ⟨14, true, (6259/15625)⟩, ⟨589, true, (49649/500000)⟩, ⟨148, true, (24757/100000)⟩, ⟨389, true, (3909/31250)⟩, ⟨358, true, (60283/500000)⟩, ⟨138, true, (67959/500000)⟩, ⟨29, true, (175851/1000000)⟩, ⟨145, true, (196569/500000)⟩, ⟨249, true, (59583/125000)⟩, ⟨237, true, (349201/1000000)⟩, ⟨48, true, (340301/1000000)⟩, ⟨27, true, (140569/1000000)⟩, ⟨37, true, (379361/1000000)⟩, ⟨67, true, (140243/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 45, 48, 49, 50, 51, 52, 53, 54, 55, 58, 61, 62, 67, 68, 72, 74, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [64, 72, 88, 37, 28, 45, 77], ⟨457, true, (207507/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [65, 73, 89, 38, 49, 41, 12], ⟨478, true, (2373/12500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [66, 74, 90, 39, 24, 16, 41], ⟨578, true, (139357/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [56, 9, 92, 54, 100, 50, 90], ⟨236, true, (32337/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 83, 34, 0, 50, 84, 19], ⟨469, true, (145399/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [67, 84, 35, 1, 22, 46, 18], ⟨689, true, (231607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 37, 90, 2, 101, 16, 26], ⟨16, true, (170703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [68, 38, 91, 3, 56, 57, 95], ⟨67, true, (8781/62500)⟩⟩]
def state76 : List Endpoint := [⟨67, true, (8781/62500)⟩, ⟨16, true, (170703/1000000)⟩, ⟨689, true, (231607/1000000)⟩, ⟨469, true, (145399/500000)⟩, ⟨236, true, (32337/250000)⟩, ⟨578, true, (139357/500000)⟩, ⟨478, true, (2373/12500)⟩, ⟨457, true, (207507/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 44, 38, 93, 95, 89, 51], ⟨368, true, (97647/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [66, 84, 85, 8, 33, 102, 19], ⟨37, true, (380053/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [67, 85, 86, 9, 48, 33], ⟨17, true, (26363/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 86, 87, 10, 59, 33, 32], ⟨78, true, (195411/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [69, 87, 88, 11, 31, 30], ⟨127, true, (4233/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [70, 88, 89, 12, 95, 29], ⟨137, true, (33913/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [71, 89, 90, 13, 47, 46, 93], ⟨367, true, (115207/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [72, 90, 91, 14, 96, 57, 58], ⟨378, true, (56787/500000)⟩⟩]
def state77 : List Endpoint := [⟨378, true, (56787/500000)⟩, ⟨367, true, (115207/1000000)⟩, ⟨137, true, (33913/200000)⟩, ⟨127, true, (4233/25000)⟩, ⟨78, true, (195411/500000)⟩, ⟨17, true, (26363/200000)⟩, ⟨37, true, (380053/1000000)⟩, ⟨368, true, (97647/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [73, 91, 92, 15, 27, 55, 71], ⟨789, false, (106211/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [73, 89, 42, 93, 113, 112, 61], ⟨27, true, (140697/1000000)⟩⟩, ⟨.polynomial 54, [108, 107, 23], ⟨48, true, (341061/1000000)⟩⟩, ⟨.polynomial 98, [48, 8, 94], ⟨15, true, (97429/250000)⟩⟩, ⟨.polynomial 55, [13, 109, 55], ⟨18, true, (98679/250000)⟩⟩, ⟨.polynomial 0, [10, 109, 93], ⟨19, true, (63563/200000)⟩⟩, ⟨.polynomial 57, [111, 34, 16], ⟨89, true, (523533/1000000)⟩⟩, ⟨.polynomial 58, [19, 53, 102], ⟨123, true, (371193/1000000)⟩⟩]
def state78 : List Endpoint := [⟨123, true, (371193/1000000)⟩, ⟨89, true, (523533/1000000)⟩, ⟨19, true, (63563/200000)⟩, ⟨18, true, (98679/250000)⟩, ⟨15, true, (97429/250000)⟩, ⟨48, true, (341061/1000000)⟩, ⟨27, true, (140697/1000000)⟩, ⟨789, false, (106211/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨123, true, (371193/1000000)⟩, ⟨89, true, (523533/1000000)⟩, ⟨19, true, (63563/200000)⟩, ⟨18, true, (98679/250000)⟩, ⟨15, true, (97429/250000)⟩, ⟨48, true, (341061/1000000)⟩, ⟨27, true, (140697/1000000)⟩, ⟨789, false, (106211/250000)⟩, ⟨378, true, (56787/500000)⟩, ⟨367, true, (115207/1000000)⟩, ⟨137, true, (33913/200000)⟩, ⟨127, true, (4233/25000)⟩, ⟨78, true, (195411/500000)⟩, ⟨37, true, (380053/1000000)⟩, ⟨368, true, (97647/1000000)⟩, ⟨67, true, (8781/62500)⟩, ⟨16, true, (170703/1000000)⟩, ⟨689, true, (231607/1000000)⟩, ⟨469, true, (145399/500000)⟩, ⟨236, true, (32337/250000)⟩, ⟨578, true, (139357/500000)⟩, ⟨478, true, (2373/12500)⟩, ⟨457, true, (207507/1000000)⟩, ⟨137, false, (306139/1000000)⟩, ⟨357, true, (311487/1000000)⟩, ⟨279, true, (30313/250000)⟩, ⟨267, true, (52557/500000)⟩, ⟨257, true, (61281/250000)⟩, ⟨468, true, (155061/1000000)⟩, ⟨678, true, (156719/1000000)⟩, ⟨169, true, (343109/1000000)⟩, ⟨156, true, (206933/500000)⟩, ⟨134, false, (303431/500000)⟩, ⟨13, true, (194767/500000)⟩, ⟨149, true, (350829/1000000)⟩, ⟨124, true, (508709/1000000)⟩, ⟨58, true, (522497/1000000)⟩, ⟨34, true, (317067/1000000)⟩, ⟨379, true, (218627/1000000)⟩, ⟨178, true, (33411/250000)⟩, ⟨56, true, (94521/500000)⟩, ⟨14, true, (6259/15625)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (228663182117/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 39, 43, 46, 48, 50, 51, 58, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 59, [19, 26, 9], ⟨237, true, (349669/1000000)⟩⟩, ⟨.polynomial 60, [76, 75, 19], ⟨249, true, (238399/500000)⟩⟩, ⟨.polynomial 61, [29, 13, 67], ⟨125, true, (126861/250000)⟩⟩, ⟨.polynomial 62, [14, 28, 65], ⟨129, true, (95893/250000)⟩⟩, ⟨.polynomial 63, [28, 14, 69], ⟨135, true, (143513/250000)⟩⟩, ⟨.polynomial 91, [15, 43, 67], ⟨139, true, (60149/125000)⟩⟩, ⟨.polynomial 1, [28, 72, 71], ⟨145, true, (393507/1000000)⟩⟩, ⟨.polynomial 64, [72, 27, 46], ⟨158, true, (252679/500000)⟩⟩]
def state79 : List Endpoint := [⟨158, true, (252679/500000)⟩, ⟨145, true, (393507/1000000)⟩, ⟨139, true, (60149/125000)⟩, ⟨135, true, (143513/250000)⟩, ⟨129, true, (95893/250000)⟩, ⟨125, true, (126861/250000)⟩, ⟨249, true, (238399/500000)⟩, ⟨237, true, (349669/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 99, [94, 5, 93, 84, 58], ⟨25, true, (189623/1000000)⟩⟩, ⟨.polynomial 65, [95, 5, 94, 7, 59], ⟨29, true, (141/800)⟩⟩, ⟨.polynomial 4, [10, 81, 87, 82, 63], ⟨138, true, (68023/500000)⟩⟩, ⟨.polynomial 67, [84, 0, 82, 6, 43], ⟨358, true, (12077/100000)⟩⟩, ⟨.polynomial 68, [83, 6, 82, 1, 44], ⟨389, true, (125351/1000000)⟩⟩, ⟨.polynomial 69, [54, 81, 18, 6, 70], ⟨148, true, (248497/1000000)⟩⟩, ⟨.polynomial 100, [82, 78, 81, 6, 61], ⟨589, true, (3993/40000)⟩⟩, ⟨.polynomial 7, [48, 49, 17, 87, 63], ⟨14, true, (401897/1000000)⟩⟩]
def state80 : List Endpoint := [⟨14, true, (401897/1000000)⟩, ⟨589, true, (3993/40000)⟩, ⟨148, true, (248497/1000000)⟩, ⟨389, true, (125351/1000000)⟩, ⟨358, true, (12077/100000)⟩, ⟨138, true, (68023/500000)⟩, ⟨29, true, (141/800)⟩, ⟨25, true, (189623/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 101, [0, 81, 20, 82, 63], ⟨17, true, (66033/500000)⟩⟩, ⟨.polynomial 9, [52, 82, 14, 83, 64], ⟨127, true, (84763/500000)⟩⟩, ⟨.polynomial 10, [90, 83, 13, 84, 65], ⟨137, true, (169601/1000000)⟩⟩, ⟨.polynomial 11, [91, 49, 88, 53, 67], ⟨146, true, (66837/250000)⟩⟩, ⟨.polynomial 92, [10, 82, 98, 16, 74], ⟨279, true, (759/6250)⟩⟩, ⟨.polynomial 103, [99, 6, 22, 84, 28], ⟨59, true, (27291/200000)⟩⟩, ⟨.polynomial 13, [20, 85, 1, 89, 64], ⟨259, true, (33337/200000)⟩⟩, ⟨.polynomial 75, [93, 87, 17, 90, 69], ⟨359, true, (31553/250000)⟩⟩]
def state81 : List Endpoint := [⟨359, true, (31553/250000)⟩, ⟨259, true, (33337/200000)⟩, ⟨59, true, (27291/200000)⟩, ⟨279, true, (759/6250)⟩, ⟨146, true, (66837/250000)⟩, ⟨137, true, (169601/1000000)⟩, ⟨127, true, (84763/500000)⟩, ⟨17, true, (66033/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 102, [93, 60, 38, 28, 13, 64, 84], ⟨168, true, (65811/500000)⟩⟩, ⟨.polynomial 15, [98, 41, 18, 107, 20, 105, 57], ⟨56, true, (189429/1000000)⟩⟩, ⟨.polynomial 17, [98, 105, 6, 107, 95, 31, 81], ⟨346, true, (65611/500000)⟩⟩, ⟨.polynomial 77, [22, 106, 58, 108, 96, 63, 82], ⟨356, true, (188589/1000000)⟩⟩, ⟨.polynomial 78, [97, 29, 58, 109, 22, 107, 83], ⟨369, true, (16829/100000)⟩⟩, ⟨.polynomial 81, [62, 103, 23, 113, 31, 48, 87], ⟨126, true, (14921/100000)⟩⟩, ⟨.polynomial 94, [93, 14, 108, 23, 8, 96, 76], ⟨57, true, (165323/1000000)⟩⟩, ⟨.polynomial 84, [68, 96, 104, 14, 114, 97, 54], ⟨45, true, (321327/1000000)⟩⟩]
def state82 : List Endpoint := [⟨45, true, (321327/1000000)⟩, ⟨57, true, (165323/1000000)⟩, ⟨126, true, (14921/100000)⟩, ⟨369, true, (16829/100000)⟩, ⟨356, true, (188589/1000000)⟩, ⟨346, true, (65611/500000)⟩, ⟨56, true, (189429/1000000)⟩, ⟨168, true, (65811/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 85, [100, 15, 68, 98, 37, 97, 89], ⟨178, true, (8387/62500)⟩⟩, ⟨.polynomial 95, [120, 62, 32, 112, 39, 47, 77], ⟨268, true, (101191/1000000)⟩⟩, ⟨.polynomial 86, [107, 9, 27, 48, 29, 62, 66], ⟨568, true, (241727/1000000)⟩⟩, ⟨.polynomial 31, [118, 97, 30, 113, 68, 98, 91], ⟨379, true, (54719/250000)⟩⟩, ⟨.polynomial 104, [28, 114, 39, 99, 72, 98, 92], ⟨789, true, (104031/500000)⟩⟩, ⟨.polynomial 32, [110, 99, 30, 1, 109, 100, 86], ⟨479, true, (165039/1000000)⟩⟩, ⟨.polynomial 33, [120, 118, 11], ⟨34, true, (158611/500000)⟩⟩, ⟨.polynomial 35, [8, 22, 104], ⟨15, true, (390389/1000000)⟩⟩]
def state83 : List Endpoint := [⟨15, true, (390389/1000000)⟩, ⟨34, true, (158611/500000)⟩, ⟨479, true, (165039/1000000)⟩, ⟨789, true, (104031/500000)⟩, ⟨379, true, (54719/250000)⟩, ⟨568, true, (241727/1000000)⟩, ⟨268, true, (101191/1000000)⟩, ⟨178, true, (8387/62500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨15, true, (390389/1000000)⟩, ⟨34, true, (158611/500000)⟩, ⟨479, true, (165039/1000000)⟩, ⟨789, true, (104031/500000)⟩, ⟨379, true, (54719/250000)⟩, ⟨568, true, (241727/1000000)⟩, ⟨268, true, (101191/1000000)⟩, ⟨178, true, (8387/62500)⟩, ⟨45, true, (321327/1000000)⟩, ⟨57, true, (165323/1000000)⟩, ⟨126, true, (14921/100000)⟩, ⟨369, true, (16829/100000)⟩, ⟨356, true, (188589/1000000)⟩, ⟨346, true, (65611/500000)⟩, ⟨56, true, (189429/1000000)⟩, ⟨168, true, (65811/500000)⟩, ⟨359, true, (31553/250000)⟩, ⟨259, true, (33337/200000)⟩, ⟨279, true, (759/6250)⟩, ⟨146, true, (66837/250000)⟩, ⟨137, true, (169601/1000000)⟩, ⟨127, true, (84763/500000)⟩, ⟨17, true, (66033/500000)⟩, ⟨14, true, (401897/1000000)⟩, ⟨589, true, (3993/40000)⟩, ⟨148, true, (248497/1000000)⟩, ⟨389, true, (125351/1000000)⟩, ⟨358, true, (12077/100000)⟩, ⟨138, true, (68023/500000)⟩, ⟨29, true, (141/800)⟩, ⟨25, true, (189623/1000000)⟩, ⟨145, true, (393507/1000000)⟩, ⟨249, true, (238399/500000)⟩, ⟨237, true, (349669/1000000)⟩, ⟨48, true, (341061/1000000)⟩, ⟨27, true, (140697/1000000)⟩, ⟨789, false, (106211/250000)⟩, ⟨378, true, (56787/500000)⟩, ⟨367, true, (115207/1000000)⟩, ⟨78, true, (195411/500000)⟩, ⟨37, true, (380053/1000000)⟩, ⟨67, true, (8781/62500)⟩, ⟨16, true, (170703/1000000)⟩, ⟨689, true, (231607/1000000)⟩, ⟨578, true, (139357/500000)⟩, ⟨478, true, (2373/12500)⟩, ⟨357, true, (311487/1000000)⟩, ⟨257, true, (61281/250000)⟩, ⟨169, true, (343109/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 38, 39, 45, 46, 47, 48, 49, 52, 53, 55, 56, 57, 60, 61, 64, 67, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 36, [14, 85, 5], ⟨58, true, (131039/250000)⟩⟩, ⟨.polynomial 105, [43, 86, 16], ⟨18, true, (15813/40000)⟩⟩, ⟨.polynomial 37, [24, 86, 71], ⟨19, true, (159033/500000)⟩⟩, ⟨.polynomial 96, [85, 13, 22], ⟨124, true, (254779/500000)⟩⟩, ⟨.polynomial 40, [51, 25, 76], ⟨125, true, (10153/20000)⟩⟩, ⟨.polynomial 41, [26, 23, 74], ⟨129, true, (191983/500000)⟩⟩, ⟨.polynomial 42, [12, 87, 49], ⟨289, true, (212899/500000)⟩⟩, ⟨.polynomial 88, [53, 27, 79], ⟨135, true, (71761/125000)⟩⟩]
def state84 : List Endpoint := [⟨135, true, (71761/125000)⟩, ⟨289, true, (212899/500000)⟩, ⟨129, true, (191983/500000)⟩, ⟨125, true, (10153/20000)⟩, ⟨124, true, (254779/500000)⟩, ⟨19, true, (159033/500000)⟩, ⟨18, true, (15813/40000)⟩, ⟨58, true, (131039/250000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 43, [28, 12, 77], ⟨139, true, (481477/1000000)⟩⟩, ⟨.polynomial 45, [82, 11, 78], ⟨149, true, (351039/1000000)⟩⟩, ⟨.polynomial 46, [82, 54, 17], ⟨158, true, (252953/500000)⟩⟩, ⟨.polynomial 47, [18, 80, 14], ⟨189, true, (217627/500000)⟩⟩, ⟨.polynomial 49, [60, 73], ⟨69, true, (4983/25000)⟩⟩, ⟨.polynomial 97, [58, 49], ⟨489, true, (111/1000)⟩⟩, ⟨.polynomial 51, [14], ⟨13, true, (390389/1000000)⟩⟩, ⟨.polynomial 52, [46], ⟨134, false, (606493/1000000)⟩⟩]
def state85 : List Endpoint := [⟨134, false, (606493/1000000)⟩, ⟨13, true, (390389/1000000)⟩, ⟨489, true, (111/1000)⟩, ⟨69, true, (4983/25000)⟩, ⟨189, true, (217627/500000)⟩, ⟨158, true, (252953/500000)⟩, ⟨149, true, (351039/1000000)⟩, ⟨139, true, (481477/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [84, 29, 102, 104, 16, 8, 47], ⟨156, true, (20729/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [85, 30, 103, 105, 14, 8, 7], ⟨169, true, (42937/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 94, 60, 106, 57, 55, 25], ⟨678, true, (157139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [70, 57, 60, 107, 53, 97, 64], ⟨468, true, (155519/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [81, 89, 104, 42, 50, 15, 37], ⟨257, true, (393/1600)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [82, 90, 105, 43, 111, 31, 102], ⟨267, true, (105193/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [83, 91, 106, 44, 51, 16], ⟨279, true, (60763/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [84, 92, 107, 45, 112, 15, 39], ⟨357, true, (155797/500000)⟩⟩]
def state86 : List Endpoint := [⟨357, true, (155797/500000)⟩, ⟨279, true, (60763/500000)⟩, ⟨267, true, (105193/1000000)⟩, ⟨257, true, (393/1600)⟩, ⟨468, true, (155519/1000000)⟩, ⟨678, true, (157139/1000000)⟩, ⟨169, true, (42937/125000)⟩, ⟨156, true, (20729/50000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [85, 93, 108, 46, 9, 79], ⟨137, false, (152977/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [86, 94, 109, 47, 33, 56, 99], ⟨457, true, (103859/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [87, 95, 110, 48, 60, 51, 12], ⟨478, true, (190733/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [88, 96, 111, 49, 26, 16, 51], ⟨578, true, (69991/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [78, 9, 113, 69, 121, 61, 111], ⟨236, true, (25883/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 105, 39, 0, 61, 106, 19], ⟨469, true, (290873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [89, 106, 40, 1, 23, 56, 18], ⟨689, true, (23237/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [89, 42, 112, 2, 122, 16, 28], ⟨16, true, (17091/100000)⟩⟩]
def state87 : List Endpoint := [⟨16, true, (17091/100000)⟩, ⟨689, true, (23237/100000)⟩, ⟨469, true, (290873/1000000)⟩, ⟨236, true, (25883/200000)⟩, ⟨578, true, (69991/250000)⟩, ⟨478, true, (190733/1000000)⟩, ⟨457, true, (103859/500000)⟩, ⟨137, false, (152977/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨16, true, (17091/100000)⟩, ⟨689, true, (23237/100000)⟩, ⟨469, true, (290873/1000000)⟩, ⟨236, true, (25883/200000)⟩, ⟨578, true, (69991/250000)⟩, ⟨478, true, (190733/1000000)⟩, ⟨457, true, (103859/500000)⟩, ⟨137, false, (152977/500000)⟩, ⟨357, true, (155797/500000)⟩, ⟨279, true, (60763/500000)⟩, ⟨267, true, (105193/1000000)⟩, ⟨257, true, (393/1600)⟩, ⟨468, true, (155519/1000000)⟩, ⟨678, true, (157139/1000000)⟩, ⟨169, true, (42937/125000)⟩, ⟨156, true, (20729/50000)⟩, ⟨134, false, (606493/1000000)⟩, ⟨13, true, (390389/1000000)⟩, ⟨489, true, (111/1000)⟩, ⟨69, true, (4983/25000)⟩, ⟨149, true, (351039/1000000)⟩, ⟨135, true, (71761/125000)⟩, ⟨125, true, (10153/20000)⟩, ⟨124, true, (254779/500000)⟩, ⟨18, true, (15813/40000)⟩, ⟨58, true, (131039/250000)⟩, ⟨15, true, (390389/1000000)⟩, ⟨34, true, (158611/500000)⟩, ⟨479, true, (165039/1000000)⟩, ⟨379, true, (54719/250000)⟩, ⟨178, true, (8387/62500)⟩, ⟨57, true, (165323/1000000)⟩, ⟨126, true, (14921/100000)⟩, ⟨369, true, (16829/100000)⟩, ⟨356, true, (188589/1000000)⟩, ⟨346, true, (65611/500000)⟩, ⟨56, true, (189429/1000000)⟩, ⟨168, true, (65811/500000)⟩, ⟨146, true, (66837/250000)⟩, ⟨14, true, (401897/1000000)⟩, ⟨589, true, (3993/40000)⟩, ⟨358, true, (12077/100000)⟩, ⟨138, true, (68023/500000)⟩, ⟨29, true, (141/800)⟩, ⟨48, true, (341061/1000000)⟩, ⟨27, true, (140697/1000000)⟩, ⟨37, true, (380053/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 27, 28, 30, 31, 32, 33, 34, 36, 39, 41, 42, 43, 44, 45, 46, 47, 51, 55, 56, 59, 60, 61, 66, 67, 72, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [56, 33, 79, 3, 45, 46, 82], ⟨67, true, (140641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 39, 33, 81, 82, 77, 43], ⟨368, true, (97661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 72, 73, 8, 29, 89, 19], ⟨37, true, (38047/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [55, 73, 74, 9, 42, 29], ⟨17, true, (66089/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [56, 74, 75, 10, 48, 29, 28], ⟨78, true, (391827/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [57, 75, 76, 11, 28, 27], ⟨127, true, (84851/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [58, 76, 77, 12, 83, 27], ⟨137, true, (169607/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [59, 77, 78, 13, 42, 41, 81], ⟨367, true, (115323/1000000)⟩⟩]
def state88 : List Endpoint := [⟨367, true, (115323/1000000)⟩, ⟨137, true, (169607/1000000)⟩, ⟨127, true, (84851/500000)⟩, ⟨78, true, (391827/1000000)⟩, ⟨17, true, (66089/500000)⟩, ⟨37, true, (38047/100000)⟩, ⟨368, true, (97661/1000000)⟩, ⟨67, true, (140641/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [60, 78, 79, 14, 84, 49, 50], ⟨378, true, (14209/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [61, 79, 80, 15, 27, 49, 59], ⟨789, false, (424601/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [61, 77, 38, 81, 100, 99, 53], ⟨27, true, (4399/31250)⟩⟩, ⟨.polynomial 54, [95, 94, 23], ⟨48, true, (341519/1000000)⟩⟩, ⟨.polynomial 98, [43, 8, 82], ⟨15, true, (390501/1000000)⟩⟩, ⟨.polynomial 55, [13, 96, 50], ⟨18, true, (98883/250000)⟩⟩, ⟨.polynomial 0, [10, 96, 81], ⟨19, true, (159089/500000)⟩⟩, ⟨.polynomial 57, [98, 34, 16], ⟨89, true, (52469/100000)⟩⟩]
def state89 : List Endpoint := [⟨89, true, (52469/100000)⟩, ⟨19, true, (159089/500000)⟩, ⟨18, true, (98883/250000)⟩, ⟨15, true, (390501/1000000)⟩, ⟨48, true, (341519/1000000)⟩, ⟨27, true, (4399/31250)⟩, ⟨789, false, (424601/1000000)⟩, ⟨378, true, (14209/125000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 58, [19, 48, 90], ⟨123, true, (2973/8000)⟩⟩, ⟨.polynomial 59, [20, 27, 9], ⟨237, true, (349931/1000000)⟩⟩, ⟨.polynomial 60, [98, 97, 20], ⟨249, true, (476873/1000000)⟩⟩, ⟨.polynomial 61, [30, 13, 89], ⟨125, true, (508327/1000000)⟩⟩, ⟨.polynomial 62, [14, 29, 87], ⟨129, true, (96057/250000)⟩⟩, ⟨.polynomial 63, [29, 14, 91], ⟨135, true, (574201/1000000)⟩⟩, ⟨.polynomial 91, [15, 51, 89], ⟨139, true, (481483/1000000)⟩⟩, ⟨.polynomial 1, [29, 94, 93], ⟨145, true, (196859/500000)⟩⟩]
def state90 : List Endpoint := [⟨145, true, (196859/500000)⟩, ⟨139, true, (481483/1000000)⟩, ⟨135, true, (574201/1000000)⟩, ⟨129, true, (96057/250000)⟩, ⟨125, true, (508327/1000000)⟩, ⟨249, true, (476873/1000000)⟩, ⟨237, true, (349931/1000000)⟩, ⟨123, true, (2973/8000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 64, [94, 28, 54], ⟨158, true, (126789/250000)⟩⟩, ⟨.polynomial 65, [115, 4, 114, 6, 80], ⟨29, true, (22059/125000)⟩⟩, ⟨.polynomial 4, [9, 102, 107, 103, 84], ⟨138, true, (68059/500000)⟩⟩, ⟨.polynomial 67, [105, 0, 103, 5, 43], ⟨358, true, (30221/250000)⟩⟩, ⟨.polynomial 68, [104, 5, 103, 1, 44], ⟨389, true, (125499/1000000)⟩⟩, ⟨.polynomial 69, [68, 102, 17, 5, 91], ⟨148, true, (249041/1000000)⟩⟩, ⟨.polynomial 100, [103, 99, 102, 5, 82], ⟨589, true, (801/8000)⟩⟩, ⟨.polynomial 7, [48, 51, 16, 108, 84], ⟨14, true, (100671/250000)⟩⟩]
def state91 : List Endpoint := [⟨14, true, (100671/250000)⟩, ⟨589, true, (801/8000)⟩, ⟨148, true, (249041/1000000)⟩, ⟨389, true, (125499/1000000)⟩, ⟨358, true, (30221/250000)⟩, ⟨138, true, (68059/500000)⟩, ⟨29, true, (22059/125000)⟩, ⟨158, true, (126789/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨14, true, (100671/250000)⟩, ⟨589, true, (801/8000)⟩, ⟨148, true, (249041/1000000)⟩, ⟨389, true, (125499/1000000)⟩, ⟨358, true, (30221/250000)⟩, ⟨138, true, (68059/500000)⟩, ⟨29, true, (22059/125000)⟩, ⟨158, true, (126789/250000)⟩, ⟨145, true, (196859/500000)⟩, ⟨139, true, (481483/1000000)⟩, ⟨135, true, (574201/1000000)⟩, ⟨129, true, (96057/250000)⟩, ⟨125, true, (508327/1000000)⟩, ⟨249, true, (476873/1000000)⟩, ⟨237, true, (349931/1000000)⟩, ⟨89, true, (52469/100000)⟩, ⟨19, true, (159089/500000)⟩, ⟨18, true, (98883/250000)⟩, ⟨15, true, (390501/1000000)⟩, ⟨48, true, (341519/1000000)⟩, ⟨27, true, (4399/31250)⟩, ⟨789, false, (424601/1000000)⟩, ⟨378, true, (14209/125000)⟩, ⟨367, true, (115323/1000000)⟩, ⟨78, true, (391827/1000000)⟩, ⟨37, true, (38047/100000)⟩, ⟨368, true, (97661/1000000)⟩, ⟨67, true, (140641/1000000)⟩, ⟨16, true, (17091/100000)⟩, ⟨689, true, (23237/100000)⟩, ⟨236, true, (25883/200000)⟩, ⟨578, true, (69991/250000)⟩, ⟨478, true, (190733/1000000)⟩, ⟨137, false, (152977/500000)⟩, ⟨357, true, (155797/500000)⟩, ⟨257, true, (393/1600)⟩, ⟨468, true, (155519/1000000)⟩, ⟨678, true, (157139/1000000)⟩, ⟨169, true, (42937/125000)⟩, ⟨156, true, (20729/50000)⟩, ⟨134, false, (606493/1000000)⟩, ⟨13, true, (390389/1000000)⟩, ⟨149, true, (351039/1000000)⟩, ⟨124, true, (254779/500000)⟩, ⟨58, true, (131039/250000)⟩, ⟨34, true, (158611/500000)⟩, ⟨56, true, (189429/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 43, 44, 45, 46, 47, 48, 49, 52, 55, 57, 59, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 101, [0, 69, 18, 70, 52], ⟨17, true, (16541/125000)⟩⟩, ⟨.polynomial 9, [44, 70, 13, 71, 53], ⟨127, true, (33963/200000)⟩⟩, ⟨.polynomial 10, [78, 71, 12, 72, 54], ⟨137, true, (84813/500000)⟩⟩, ⟨.polynomial 11, [79, 41, 76, 45, 56], ⟨146, true, (2141/8000)⟩⟩, ⟨.polynomial 92, [10, 70, 85, 15, 62], ⟨279, true, (121631/1000000)⟩⟩, ⟨.polynomial 103, [86, 6, 20, 72, 26], ⟨59, true, (34213/250000)⟩⟩, ⟨.polynomial 75, [80, 74, 15, 77, 57], ⟨359, true, (15783/125000)⟩⟩, ⟨.polynomial 102, [80, 51, 33, 25, 12, 53, 71], ⟨168, true, (16497/125000)⟩⟩]
def state92 : List Endpoint := [⟨168, true, (16497/125000)⟩, ⟨359, true, (15783/125000)⟩, ⟨59, true, (34213/250000)⟩, ⟨279, true, (121631/1000000)⟩, ⟨146, true, (2141/8000)⟩, ⟨137, true, (84813/500000)⟩, ⟨127, true, (33963/200000)⟩, ⟨17, true, (16541/125000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 15, [85, 36, 16, 93, 18, 91, 48], ⟨56, true, (3793/20000)⟩⟩, ⟨.polynomial 16, [85, 90, 51, 34, 83, 8, 62], ⟨47, true, (74341/250000)⟩⟩, ⟨.polynomial 77, [20, 92, 49, 94, 83, 54, 69], ⟨356, true, (23613/125000)⟩⟩, ⟨.polynomial 78, [84, 26, 49, 95, 20, 93, 70], ⟨369, true, (168519/1000000)⟩⟩, ⟨.polynomial 81, [53, 90, 21, 99, 28, 42, 74], ⟨126, true, (149423/1000000)⟩⟩, ⟨.polynomial 106, [3, 39, 45, 98, 32, 36, 61], ⟨346, true, (131447/1000000)⟩⟩, ⟨.polynomial 94, [81, 14, 95, 22, 8, 84, 65], ⟨57, true, (165571/1000000)⟩⟩, ⟨.polynomial 84, [60, 84, 92, 14, 101, 85, 48], ⟨45, true, (321693/1000000)⟩⟩]
def state93 : List Endpoint := [⟨45, true, (321693/1000000)⟩, ⟨57, true, (165571/1000000)⟩, ⟨346, true, (131447/1000000)⟩, ⟨126, true, (149423/1000000)⟩, ⟨369, true, (168519/1000000)⟩, ⟨356, true, (23613/125000)⟩, ⟨47, true, (74341/250000)⟩, ⟨56, true, (3793/20000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 85, [88, 15, 60, 86, 35, 85, 77], ⟨178, true, (134513/1000000)⟩⟩, ⟨.polynomial 95, [107, 54, 31, 99, 37, 43, 66], ⟨268, true, (101311/1000000)⟩⟩, ⟨.polynomial 86, [95, 10, 26, 44, 28, 54, 58], ⟨568, true, (121237/500000)⟩⟩, ⟨.polynomial 31, [105, 85, 29, 100, 60, 86, 79], ⟨379, true, (109511/500000)⟩⟩, ⟨.polynomial 104, [27, 101, 37, 87, 64, 86, 80], ⟨789, true, (208687/1000000)⟩⟩, ⟨.polynomial 32, [98, 87, 29, 1, 97, 88, 75], ⟨479, true, (4129/25000)⟩⟩, ⟨.polynomial 33, [107, 105, 8], ⟨34, true, (317447/1000000)⟩⟩, ⟨.polynomial 35, [8, 22, 92], ⟨15, true, (390899/1000000)⟩⟩]
def state94 : List Endpoint := [⟨15, true, (390899/1000000)⟩, ⟨34, true, (317447/1000000)⟩, ⟨479, true, (4129/25000)⟩, ⟨789, true, (208687/1000000)⟩, ⟨379, true, (109511/500000)⟩, ⟨568, true, (121237/500000)⟩, ⟨268, true, (101311/1000000)⟩, ⟨178, true, (134513/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 36, [15, 106, 5], ⟨58, true, (131281/250000)⟩⟩, ⟨.polynomial 105, [53, 107, 17], ⟨18, true, (197943/500000)⟩⟩, ⟨.polynomial 37, [25, 107, 92], ⟨19, true, (39791/125000)⟩⟩, ⟨.polynomial 96, [106, 14, 23], ⟨124, true, (15939/31250)⟩⟩, ⟨.polynomial 40, [63, 26, 97], ⟨125, true, (12711/25000)⟩⟩, ⟨.polynomial 41, [27, 24, 95], ⟨129, true, (192223/500000)⟩⟩, ⟨.polynomial 42, [12, 108, 59], ⟨289, true, (426681/1000000)⟩⟩, ⟨.polynomial 88, [65, 28, 100], ⟨135, true, (28711/50000)⟩⟩]
def state95 : List Endpoint := [⟨135, true, (28711/50000)⟩, ⟨289, true, (426681/1000000)⟩, ⟨129, true, (192223/500000)⟩, ⟨125, true, (12711/25000)⟩, ⟨124, true, (15939/31250)⟩, ⟨19, true, (39791/125000)⟩, ⟨18, true, (197943/500000)⟩, ⟨58, true, (131281/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨135, true, (28711/50000)⟩, ⟨289, true, (426681/1000000)⟩, ⟨129, true, (192223/500000)⟩, ⟨125, true, (12711/25000)⟩, ⟨124, true, (15939/31250)⟩, ⟨19, true, (39791/125000)⟩, ⟨18, true, (197943/500000)⟩, ⟨58, true, (131281/250000)⟩, ⟨15, true, (390899/1000000)⟩, ⟨34, true, (317447/1000000)⟩, ⟨479, true, (4129/25000)⟩, ⟨789, true, (208687/1000000)⟩, ⟨379, true, (109511/500000)⟩, ⟨178, true, (134513/1000000)⟩, ⟨45, true, (321693/1000000)⟩, ⟨57, true, (165571/1000000)⟩, ⟨346, true, (131447/1000000)⟩, ⟨126, true, (149423/1000000)⟩, ⟨369, true, (168519/1000000)⟩, ⟨356, true, (23613/125000)⟩, ⟨168, true, (16497/125000)⟩, ⟨359, true, (15783/125000)⟩, ⟨146, true, (2141/8000)⟩, ⟨137, true, (84813/500000)⟩, ⟨17, true, (16541/125000)⟩, ⟨14, true, (100671/250000)⟩, ⟨589, true, (801/8000)⟩, ⟨148, true, (249041/1000000)⟩, ⟨389, true, (125499/1000000)⟩, ⟨358, true, (30221/250000)⟩, ⟨138, true, (68059/500000)⟩, ⟨29, true, (22059/125000)⟩, ⟨145, true, (196859/500000)⟩, ⟨249, true, (476873/1000000)⟩, ⟨237, true, (349931/1000000)⟩, ⟨48, true, (341519/1000000)⟩, ⟨27, true, (4399/31250)⟩, ⟨789, false, (424601/1000000)⟩, ⟨378, true, (14209/125000)⟩, ⟨367, true, (115323/1000000)⟩, ⟨78, true, (391827/1000000)⟩, ⟨37, true, (38047/100000)⟩, ⟨67, true, (140641/1000000)⟩, ⟨16, true, (17091/100000)⟩, ⟨578, true, (69991/250000)⟩, ⟨478, true, (190733/1000000)⟩, ⟨169, true, (42937/125000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 24, 25, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 40, 45, 46, 51, 52, 53, 54, 55, 56, 57, 59, 60, 63, 64, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 43, [23, 12, 66], ⟨139, true, (30103/62500)⟩⟩, ⟨.polynomial 45, [71, 11, 67], ⟨149, true, (8779/25000)⟩⟩, ⟨.polynomial 46, [71, 46, 15], ⟨158, true, (507477/1000000)⟩⟩, ⟨.polynomial 47, [16, 69, 14], ⟨189, true, (2181/5000)⟩⟩, ⟨.polynomial 49, [50, 62], ⟨69, true, (39909/200000)⟩⟩, ⟨.polynomial 97, [50, 42], ⟨489, true, (6973/62500)⟩⟩, ⟨.polynomial 51, [14], ⟨13, true, (390899/1000000)⟩⟩, ⟨.polynomial 52, [39], ⟨134, false, (303141/500000)⟩⟩]
def state96 : List Endpoint := [⟨134, false, (303141/500000)⟩, ⟨13, true, (390899/1000000)⟩, ⟨489, true, (6973/62500)⟩, ⟨69, true, (39909/200000)⟩, ⟨189, true, (2181/5000)⟩, ⟨158, true, (507477/1000000)⟩, ⟨149, true, (8779/25000)⟩, ⟨139, true, (30103/62500)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [73, 24, 91, 93, 16, 8, 40], ⟨156, true, (207501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [74, 25, 92, 94, 14, 8, 7], ⟨169, true, (21483/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 83, 53, 95, 50, 48, 23], ⟨678, true, (78701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [60, 50, 53, 96, 46, 86, 56], ⟨468, true, (155793/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [70, 78, 93, 36, 99, 29, 90], ⟨267, true, (105239/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [71, 79, 94, 37, 44, 15], ⟨279, true, (60839/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [72, 80, 95, 38, 100, 14, 35], ⟨357, true, (311653/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [73, 81, 96, 39, 8, 68], ⟨137, false, (305843/1000000)⟩⟩]
def state97 : List Endpoint := [⟨137, false, (305843/1000000)⟩, ⟨357, true, (311653/1000000)⟩, ⟨279, true, (60839/500000)⟩, ⟨267, true, (105239/1000000)⟩, ⟨468, true, (155793/1000000)⟩, ⟨678, true, (78701/500000)⟩, ⟨169, true, (21483/62500)⟩, ⟨156, true, (207501/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [74, 82, 97, 40, 30, 48, 87], ⟨457, true, (207843/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [75, 83, 98, 41, 52, 44, 11], ⟨478, true, (23909/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [76, 84, 99, 42, 25, 15, 44], ⟨578, true, (56137/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [67, 8, 101, 61, 109, 53, 99], ⟨236, true, (32363/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [77, 93, 37, 0, 53, 94, 18], ⟨469, true, (72729/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [78, 94, 38, 1, 22, 49, 17], ⟨689, true, (116403/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [78, 40, 100, 2, 110, 15, 27], ⟨16, true, (171033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [79, 41, 101, 3, 59, 64, 104], ⟨67, true, (5629/40000)⟩⟩]
def state98 : List Endpoint := [⟨67, true, (5629/40000)⟩, ⟨16, true, (171033/1000000)⟩, ⟨689, true, (116403/500000)⟩, ⟨469, true, (72729/250000)⟩, ⟨236, true, (32363/250000)⟩, ⟨578, true, (56137/200000)⟩, ⟨478, true, (23909/125000)⟩, ⟨457, true, (207843/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨67, true, (5629/40000)⟩, ⟨16, true, (171033/1000000)⟩, ⟨689, true, (116403/500000)⟩, ⟨469, true, (72729/250000)⟩, ⟨236, true, (32363/250000)⟩, ⟨578, true, (56137/200000)⟩, ⟨478, true, (23909/125000)⟩, ⟨457, true, (207843/1000000)⟩, ⟨137, false, (305843/1000000)⟩, ⟨357, true, (311653/1000000)⟩, ⟨279, true, (60839/500000)⟩, ⟨267, true, (105239/1000000)⟩, ⟨468, true, (155793/1000000)⟩, ⟨169, true, (21483/62500)⟩, ⟨156, true, (207501/500000)⟩, ⟨134, false, (303141/500000)⟩, ⟨13, true, (390899/1000000)⟩, ⟨489, true, (6973/62500)⟩, ⟨69, true, (39909/200000)⟩, ⟨149, true, (8779/25000)⟩, ⟨135, true, (28711/50000)⟩, ⟨125, true, (12711/25000)⟩, ⟨124, true, (15939/31250)⟩, ⟨18, true, (197943/500000)⟩, ⟨58, true, (131281/250000)⟩, ⟨15, true, (390899/1000000)⟩, ⟨34, true, (317447/1000000)⟩, ⟨379, true, (109511/500000)⟩, ⟨178, true, (134513/1000000)⟩, ⟨57, true, (165571/1000000)⟩, ⟨346, true, (131447/1000000)⟩, ⟨126, true, (149423/1000000)⟩, ⟨356, true, (23613/125000)⟩, ⟨168, true, (16497/125000)⟩, ⟨146, true, (2141/8000)⟩, ⟨14, true, (100671/250000)⟩, ⟨589, true, (801/8000)⟩, ⟨358, true, (30221/250000)⟩, ⟨138, true, (68059/500000)⟩, ⟨48, true, (341519/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨124, false, (10734620733/12500000000)⟩, ⟨239, false, (364421/500000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 24, 27, 28, 30, 31, 32, 33, 36, 37, 39, 40, 41, 43, 44, 46, 49, 50, 53, 54, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 34, 31, 71, 72, 67, 38], ⟨368, true, (97669/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [46, 62, 63, 8, 27, 79, 17], ⟨37, true, (380781/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [47, 63, 64, 9, 37, 27], ⟨17, true, (66197/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 64, 65, 10, 42, 27, 26], ⟨78, true, (19621/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [49, 65, 66, 11, 26, 25], ⟨127, true, (42479/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [50, 66, 67, 12, 73, 25], ⟨137, true, (169629/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 67, 68, 13, 36, 38, 71], ⟨367, true, (57707/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [52, 68, 69, 14, 74, 44, 45], ⟨378, true, (1777/15625)⟩⟩]
def state99 : List Endpoint := [⟨378, true, (1777/15625)⟩, ⟨367, true, (57707/500000)⟩, ⟨137, true, (169629/1000000)⟩, ⟨127, true, (42479/250000)⟩, ⟨78, true, (19621/50000)⟩, ⟨17, true, (66197/500000)⟩, ⟨37, true, (380781/1000000)⟩, ⟨368, true, (97669/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [53, 69, 70, 15, 25, 44, 51], ⟨789, false, (53057/125000)⟩⟩, ⟨.polynomial 54, [84, 83, 21], ⟨48, true, (341793/1000000)⟩⟩, ⟨.polynomial 98, [39, 7, 71], ⟨15, true, (78193/200000)⟩⟩, ⟨.polynomial 55, [12, 85, 44], ⟨18, true, (396009/1000000)⟩⟩, ⟨.polynomial 0, [9, 85, 70], ⟨19, true, (159197/500000)⟩⟩, ⟨.polynomial 57, [87, 31, 15], ⟨89, true, (525351/1000000)⟩⟩, ⟨.polynomial 59, [18, 25, 7], ⟨237, true, (70021/200000)⟩⟩, ⟨.polynomial 60, [86, 85, 18], ⟨249, true, (119229/250000)⟩⟩]
def state100 : List Endpoint := [⟨249, true, (119229/250000)⟩, ⟨237, true, (70021/200000)⟩, ⟨89, true, (525351/1000000)⟩, ⟨19, true, (159197/500000)⟩, ⟨18, true, (396009/1000000)⟩, ⟨15, true, (78193/200000)⟩, ⟨48, true, (341793/1000000)⟩, ⟨789, false, (53057/125000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 62, [11, 26, 74], ⟨129, true, (192297/500000)⟩⟩, ⟨.polynomial 63, [26, 11, 78], ⟨135, true, (287141/500000)⟩⟩, ⟨.polynomial 91, [12, 45, 76], ⟨139, true, (481651/1000000)⟩⟩, ⟨.polynomial 1, [26, 81, 80], ⟨145, true, (393843/1000000)⟩⟩, ⟨.polynomial 64, [81, 25, 48], ⟨158, true, (254099/500000)⟩⟩, ⟨.polynomial 65, [102, 4, 101, 5, 69], ⟨29, true, (35319/200000)⟩⟩, ⟨.polynomial 69, [57, 86, 12, 2, 75], ⟨148, true, (49873/200000)⟩⟩, ⟨.polynomial 100, [87, 83, 86, 2, 68], ⟨589, true, (50149/500000)⟩⟩]
def state101 : List Endpoint := [⟨589, true, (50149/500000)⟩, ⟨148, true, (49873/200000)⟩, ⟨29, true, (35319/200000)⟩, ⟨158, true, (254099/500000)⟩, ⟨145, true, (393843/1000000)⟩, ⟨139, true, (481651/1000000)⟩, ⟨135, true, (287141/500000)⟩, ⟨129, true, (192297/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨589, true, (50149/500000)⟩, ⟨148, true, (49873/200000)⟩, ⟨29, true, (35319/200000)⟩, ⟨158, true, (254099/500000)⟩, ⟨145, true, (393843/1000000)⟩, ⟨139, true, (481651/1000000)⟩, ⟨135, true, (287141/500000)⟩, ⟨129, true, (192297/500000)⟩, ⟨249, true, (119229/250000)⟩, ⟨237, true, (70021/200000)⟩, ⟨89, true, (525351/1000000)⟩, ⟨19, true, (159197/500000)⟩, ⟨18, true, (396009/1000000)⟩, ⟨15, true, (78193/200000)⟩, ⟨48, true, (341793/1000000)⟩, ⟨789, false, (53057/125000)⟩, ⟨378, true, (1777/15625)⟩, ⟨367, true, (57707/500000)⟩, ⟨78, true, (19621/50000)⟩, ⟨37, true, (380781/1000000)⟩, ⟨368, true, (97669/1000000)⟩, ⟨67, true, (5629/40000)⟩, ⟨16, true, (171033/1000000)⟩, ⟨236, true, (32363/250000)⟩, ⟨478, true, (23909/125000)⟩, ⟨137, false, (305843/1000000)⟩, ⟨169, true, (21483/62500)⟩, ⟨156, true, (207501/500000)⟩, ⟨134, false, (303141/500000)⟩, ⟨13, true, (390899/1000000)⟩, ⟨149, true, (8779/25000)⟩, ⟨58, true, (131281/250000)⟩, ⟨34, true, (317447/1000000)⟩, ⟨479, false, (16689/50000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 28, 30, 32, 37, 38, 39, 40, 43, 48, 50, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 7, [29, 30, 11, 59, 38], ⟨14, true, (8063/20000)⟩⟩, ⟨.polynomial 101, [0, 53, 14, 54, 38], ⟨17, true, (132483/1000000)⟩⟩, ⟨.polynomial 10, [61, 54, 8, 55, 39], ⟨137, true, (4241/25000)⟩⟩, ⟨.polynomial 92, [5, 52, 66, 10, 44], ⟨279, true, (121737/1000000)⟩⟩, ⟨.polynomial 103, [67, 4, 14, 54, 19], ⟨59, true, (68541/500000)⟩⟩, ⟨.polynomial 13, [13, 55, 1, 59, 38], ⟨259, true, (417/2500)⟩⟩, ⟨.polynomial 15, [66, 28, 10, 73, 12, 71, 34], ⟨56, true, (189777/1000000)⟩⟩, ⟨.polynomial 16, [66, 70, 37, 26, 64, 5, 45], ⟨47, true, (7441/25000)⟩⟩]
def state102 : List Endpoint := [⟨47, true, (7441/25000)⟩, ⟨56, true, (189777/1000000)⟩, ⟨259, true, (417/2500)⟩, ⟨59, true, (68541/500000)⟩, ⟨279, true, (121737/1000000)⟩, ⟨137, true, (4241/25000)⟩, ⟨17, true, (132483/1000000)⟩, ⟨14, true, (8063/20000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 77, [14, 72, 35, 74, 64, 39, 50], ⟨356, true, (5909/31250)⟩⟩, ⟨.polynomial 78, [65, 19, 35, 75, 14, 73, 51], ⟨369, true, (168651/1000000)⟩⟩, ⟨.polynomial 81, [39, 71, 15, 79, 21, 33, 55], ⟨126, true, (149549/1000000)⟩⟩, ⟨.polynomial 106, [3, 31, 35, 78, 25, 28, 45], ⟨346, true, (8229/62500)⟩⟩, ⟨.polynomial 94, [62, 11, 75, 16, 7, 65, 48], ⟨57, true, (41429/250000)⟩⟩, ⟨.polynomial 84, [45, 65, 73, 11, 81, 66, 38], ⟨45, true, (321953/1000000)⟩⟩, ⟨.polynomial 85, [69, 12, 45, 67, 28, 66, 58], ⟨178, true, (134701/1000000)⟩⟩, ⟨.polynomial 31, [83, 64, 21, 78, 44, 65, 58], ⟨379, true, (219109/1000000)⟩⟩]
def state103 : List Endpoint := [⟨379, true, (219109/1000000)⟩, ⟨178, true, (134701/1000000)⟩, ⟨45, true, (321953/1000000)⟩, ⟨57, true, (41429/250000)⟩, ⟨346, true, (8229/62500)⟩, ⟨126, true, (149549/1000000)⟩, ⟨369, true, (168651/1000000)⟩, ⟨356, true, (5909/31250)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 104, [19, 79, 28, 66, 47, 65, 59], ⟨789, true, (209051/1000000)⟩⟩, ⟨.polynomial 32, [77, 66, 21, 1, 76, 67, 56], ⟨479, true, (10327/62500)⟩⟩, ⟨.polynomial 35, [5, 16, 70], ⟨15, true, (391199/1000000)⟩⟩, ⟨.polynomial 37, [17, 82, 68], ⟨19, true, (318483/1000000)⟩⟩, ⟨.polynomial 107, [43, 9, 76], ⟨123, true, (372001/1000000)⟩⟩, ⟨.polynomial 38, [44, 82, 11], ⟨239, true, (391103/1000000)⟩⟩, ⟨.polynomial 43, [19, 6, 71], ⟨139, true, (481749/1000000)⟩⟩, ⟨.polynomial 45, [76, 5, 72], ⟨149, true, (5488/15625)⟩⟩]
def state104 : List Endpoint := [⟨149, true, (5488/15625)⟩, ⟨139, true, (481749/1000000)⟩, ⟨239, true, (391103/1000000)⟩, ⟨123, true, (372001/1000000)⟩, ⟨19, true, (318483/1000000)⟩, ⟨15, true, (391199/1000000)⟩, ⟨479, true, (10327/62500)⟩, ⟨789, true, (209051/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨149, true, (5488/15625)⟩, ⟨139, true, (481749/1000000)⟩, ⟨239, true, (391103/1000000)⟩, ⟨123, true, (372001/1000000)⟩, ⟨19, true, (318483/1000000)⟩, ⟨15, true, (391199/1000000)⟩, ⟨789, true, (209051/1000000)⟩, ⟨379, true, (219109/1000000)⟩, ⟨178, true, (134701/1000000)⟩, ⟨45, true, (321953/1000000)⟩, ⟨346, true, (8229/62500)⟩, ⟨126, true, (149549/1000000)⟩, ⟨369, true, (168651/1000000)⟩, ⟨356, true, (5909/31250)⟩, ⟨56, true, (189777/1000000)⟩, ⟨259, true, (417/2500)⟩, ⟨17, true, (132483/1000000)⟩, ⟨14, true, (8063/20000)⟩, ⟨148, true, (49873/200000)⟩, ⟨145, true, (393843/1000000)⟩, ⟨237, true, (70021/200000)⟩, ⟨48, true, (341793/1000000)⟩, ⟨378, true, (1777/15625)⟩, ⟨367, true, (57707/500000)⟩, ⟨78, true, (19621/50000)⟩, ⟨67, true, (5629/40000)⟩, ⟨16, true, (171033/1000000)⟩, ⟨478, true, (23909/125000)⟩, ⟨78, false, (1311/2000)⟩, ⟨37, false, (120233/200000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 22, 23, 25, 28, 33, 38, 40, 41, 42, 45, 46, 48, 58, 59, 61, 63, 64, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 85, 86, 87, 88, 89, 91, 93, 94, 95] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 47, [8, 37, 6], ⟨189, true, (27297/62500)⟩⟩, ⟨.polynomial 51, [6], ⟨13, true, (391199/1000000)⟩⟩, ⟨.polynomial 52, [21], ⟨134, false, (606157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [39, 13, 53, 54, 7, 4, 3], ⟨169, true, (68773/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [39, 17, 18, 55, 52, 11, 42], ⟨679, true, (60517/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [39, 49, 31, 56, 29, 27, 13], ⟨678, true, (39389/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [35, 29, 31, 57, 27, 51, 33], ⟨468, true, (77983/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [40, 44, 55, 23, 59, 18, 53], ⟨267, true, (105267/1000000)⟩⟩]
def state105 : List Endpoint := [⟨267, true, (105267/1000000)⟩, ⟨468, true, (77983/500000)⟩, ⟨678, true, (39389/250000)⟩, ⟨679, true, (60517/500000)⟩, ⟨169, true, (68773/200000)⟩, ⟨134, false, (606157/1000000)⟩, ⟨13, true, (391199/1000000)⟩, ⟨189, true, (27297/62500)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [41, 45, 56, 24, 17, 27, 50], ⟨457, true, (207927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [37, 3, 58, 34, 63, 29, 56], ⟨236, true, (129477/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 22, 56, 0, 63, 8, 14], ⟨16, true, (85553/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [41, 51, 52, 2, 28, 16], ⟨17, true, (66261/500000)⟩⟩]
def state106 : List Endpoint := [⟨17, true, (66261/500000)⟩, ⟨16, true, (85553/500000)⟩, ⟨236, true, (129477/1000000)⟩, ⟨457, true, (207927/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-391199/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-341793/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-318483/1000000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-391103/1000000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-372001/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-417/2500),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((606157/1000000),[])]
def factor11 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-481749/1000000),[])]
def factor12 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-49873/200000),[])]
def factor13 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-27297/62500),[])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-5488/15625),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-129477/1000000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-77983/500000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-68773/200000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-85553/500000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-66261/500000),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-219109/1000000),[])]
def factor24 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-105267/1000000),[])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-60517/500000),[])]
def factor26 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation38
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (8661249/6250000)
end CoordinateRelation38
def factor38 : Polynomial := [((426847/500000),[2, 11]), ((6651323/12500000),[0, 2]), ((-6651323/12500000),[0, 10]), ((-8661249/6250000),[4, 11]), ((8661249/6250000),[10]), ((-8661249/6250000),[2])]
namespace CoordinateRelation39
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (153091129/100000000)
end CoordinateRelation39
def factor39 : Polynomial := [((426847/500000),[2, 11]), ((-67721729/100000000),[5, 10]), ((67721729/100000000),[2, 5]), ((-153091129/100000000),[4, 11]), ((153091129/100000000),[10]), ((-153091129/100000000),[2])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) :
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
  · have he := hb (⟨13, true, (391199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((391199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (341793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((341793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (318483/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((318483/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨239, true, (391103/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((391103/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (372001/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((372001/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (417/2500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((417/2500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (606157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((606157/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (481749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((481749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (49873/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((49873/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (27297/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((27297/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (5488/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((5488/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (129477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((129477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (77983/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((77983/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (68773/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((68773/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (85553/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((85553/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (66261/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((66261/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (219109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((219109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (105267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((105267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (60517/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((60517/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (2837/5000) (8661249/6250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (2837/5000) (321953/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (321953/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (426847/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((426847/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (251/400) (153091129/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (251/400) (393843/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (393843/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (426847/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((426847/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((71427/500000),(65419/250000)), ((76527/500000),(74609/200000)), ((719071/1000000),(2501/3125)), ((234697/500000),(9271/15625)), ((719071/1000000),(2501/3125)), ((340461/500000),(750479/1000000)), ((284649/1000000),(270363/500000)), ((220599/1000000),(374381/1000000)), ((20259/100000),(167121/500000)), ((687321/1000000),(156347/200000)), ((155431/200000),1), ((127601/1000000),(251551/1000000)), ((427607/1000000),(63607/125000)), ((949683/1000000),1)]

def box0 : Box := [((127599/1000000),(159539/500000)), ((24973/200000),(505871/1000000)), ((532927/1000000),(426847/500000)), ((234681/500000),(763221/1000000)), ((532911/1000000),(426847/500000)), ((340461/500000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((366321/500000),1), ((127569/1000000),(105357/250000)), ((31213/250000),(31657/55000)), ((382767/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127599/1000000)⟩, ⟨1,1,true,(24973/200000)⟩, ⟨2,0,false,(414159/1000000)⟩, ⟨2,5,true,(585841/1000000)⟩, ⟨3,3,true,(234681/500000)⟩, ⟨3,11,false,(105357/250000)⟩, ⟨4,0,false,(159539/500000)⟩, ⟨4,5,true,(340461/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127599/1000000),(159539/500000)), ((24973/200000),(106821/250000)), ((22051/40000),(426847/500000)), ((234681/500000),(9271/15625)), ((594407/1000000),(426847/500000)), ((340461/500000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((187037/250000),1), ((127601/1000000),(105357/250000)), ((427607/1000000),(31657/55000)), ((382767/500000),1)]
def cutGroup1 : List Cut := [⟨4,12,true,(427607/1000000)⟩, ⟨5,11,true,(127601/1000000)⟩, ⟨6,1,false,(462591/1000000)⟩, ⟨7,1,false,(106821/250000)⟩, ⟨7,2,true,(22051/40000)⟩, ⟨8,4,true,(594407/1000000)⟩, ⟨9,10,true,(187037/250000)⟩, ⟨10,3,false,(9271/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127599/1000000),(159539/500000)), ((24973/200000),(106821/250000)), ((22051/40000),(426847/500000)), ((234681/500000),(9271/15625)), ((719071/1000000),(426847/500000)), ((340461/500000),(156347/200000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((187037/250000),1), ((127601/1000000),(414261/1000000)), ((427607/1000000),(56223/100000)), ((949683/1000000),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(393069/500000)⟩, ⟨12,11,false,(414261/1000000)⟩, ⟨13,13,true,(99899/125000)⟩, ⟨14,13,true,(910383/1000000)⟩, ⟨15,4,true,(719071/1000000)⟩, ⟨15,5,false,(156347/200000)⟩, ⟨15,12,false,(56223/100000)⟩, ⟨15,13,true,(949683/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127599/1000000),(159539/500000)), ((24973/200000),(106821/250000)), ((22051/40000),(426847/500000)), ((234681/500000),(9271/15625)), ((719071/1000000),(426847/500000)), ((340461/500000),(156347/200000)), ((10463/40000),(270363/500000)), ((3553/20000),(211267/500000)), ((20259/100000),(93179/200000)), ((57877/100000),(156347/200000)), ((187037/250000),1), ((127601/1000000),(389211/1000000)), ((427607/1000000),(56223/100000)), ((949683/1000000),1)]
def cutGroup3 : List Cut := [⟨16,7,true,(3553/20000)⟩, ⟨17,11,false,(389211/1000000)⟩, ⟨18,7,false,(211267/500000)⟩, ⟨19,6,true,(10463/40000)⟩, ⟨20,6,false,(270363/500000)⟩, ⟨21,9,false,(156347/200000)⟩, ⟨22,8,true,(20259/100000)⟩, ⟨23,8,false,(93179/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((127599/1000000),(159539/500000)), ((24973/200000),(106821/250000)), ((719071/1000000),(426847/500000)), ((234681/500000),(9271/15625)), ((719071/1000000),(426847/500000)), ((340461/500000),(156347/200000)), ((284649/1000000),(270363/500000)), ((220599/1000000),(374381/1000000)), ((20259/100000),(167121/500000)), ((687321/1000000),(156347/200000)), ((187037/250000),1), ((127601/1000000),(389211/1000000)), ((427607/1000000),(56223/100000)), ((949683/1000000),1)]
def cutGroup4 : List Cut := [⟨24,6,true,(138593/500000)⟩, ⟨25,8,false,(204671/500000)⟩, ⟨26,9,true,(687321/1000000)⟩, ⟨27,7,false,(374381/1000000)⟩, ⟨28,7,true,(220599/1000000)⟩, ⟨29,8,false,(167121/500000)⟩, ⟨30,6,true,(284649/1000000)⟩, ⟨31,2,true,(719071/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((127599/1000000),(305657/1000000)), ((74653/500000),(74609/200000)), ((719071/1000000),(2501/3125)), ((234681/500000),(9271/15625)), ((719071/1000000),(2501/3125)), ((340461/500000),(750479/1000000)), ((284649/1000000),(270363/500000)), ((220599/1000000),(374381/1000000)), ((20259/100000),(167121/500000)), ((687321/1000000),(156347/200000)), ((187037/250000),1), ((127601/1000000),(2623/10000)), ((427607/1000000),(63607/125000)), ((949683/1000000),1)]
def cutGroup5 : List Cut := [⟨32,2,false,(2501/3125)⟩, ⟨32,11,false,(2623/10000)⟩, ⟨33,4,false,(2501/3125)⟩, ⟨34,5,false,(750479/1000000)⟩, ⟨34,12,false,(63607/125000)⟩, ⟨35,1,true,(74653/500000)⟩, ⟨36,1,false,(74609/200000)⟩, ⟨37,0,false,(305657/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨38,10,true,(189029/250000)⟩, ⟨39,10,true,(155431/200000)⟩, ⟨0,0,true,(71427/500000)⟩, ⟨1,1,true,(76527/500000)⟩, ⟨2,0,false,(65419/250000)⟩, ⟨3,3,true,(234697/500000)⟩, ⟨3,11,false,(251551/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor4.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor4 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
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
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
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
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  exact coordinate_false p hbox hs hstate106


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmmmp
