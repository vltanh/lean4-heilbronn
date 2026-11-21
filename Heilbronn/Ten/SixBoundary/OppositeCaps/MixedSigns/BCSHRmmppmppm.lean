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

/-! The scalar contradiction of the BC/SH route Rmmppmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmppm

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨49, false, (208822976139/250000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨125, true, (69416594339/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (426847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((426847/500000))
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
    cap_seed hs (2,3,5) true (364421/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((364421/500000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,5,1) true (69416594339/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-69416594339/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (484131663047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-484131663047/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,5) true (3330748211/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3330748211/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (41177023861/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-41177023861/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [52, 26, 44, 35, 5], ⟨34, true, (147519/500000)⟩⟩, ⟨.polynomial 1, [0, 25, 47, 29, 12], ⟨346, true, (53939/500000)⟩⟩, ⟨.polynomial 2, [50, 26, 48, 27, 13], ⟨356, true, (77943/500000)⟩⟩, ⟨.polynomial 3, [49, 26, 47, 27, 14], ⟨369, true, (142309/1000000)⟩⟩, ⟨.polynomial 4, [51, 26, 46, 32, 8], ⟨14, true, (235813/1000000)⟩⟩, ⟨.polynomial 5, [37, 23, 35, 25, 7], ⟨127, true, (8667/62500)⟩⟩, ⟨.polynomial 6, [34, 24, 31, 26, 8], ⟨137, true, (81369/500000)⟩⟩, ⟨.polynomial 7, [35, 23, 31, 26, 10], ⟨146, true, (216549/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (216549/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨14, true, (235813/1000000)⟩, ⟨369, true, (142309/1000000)⟩, ⟨356, true, (77943/500000)⟩, ⟨346, true, (53939/500000)⟩, ⟨34, true, (147519/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 29, 48, 34, 17], ⟨359, true, (38541/250000)⟩⟩, ⟨.polynomial 9, [53, 23, 45, 5, 17], ⟨379, true, (35809/250000)⟩⟩, ⟨.polynomial 10, [39, 49, 32, 54, 38, 50, 14], ⟨49, true, (19369/50000)⟩⟩, ⟨.polynomial 11, [58, 42, 35, 62, 57, 43, 18], ⟨16, true, (155121/1000000)⟩⟩, ⟨.polynomial 12, [41, 61, 55, 46, 60, 43, 25], ⟨256, true, (3889/31250)⟩⟩, ⟨.polynomial 13, [64, 9, 44, 57, 62, 39, 18], ⟨46, true, (150089/1000000)⟩⟩, ⟨.polynomial 14, [36, 4, 32, 40, 34, 5, 17], ⟨457, true, (4389/40000)⟩⟩, ⟨.polynomial 15, [29, 10, 51, 7, 52, 35, 16], ⟨67, true, (16219/125000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (16219/125000)⟩, ⟨457, true, (4389/40000)⟩, ⟨46, true, (150089/1000000)⟩, ⟨256, true, (3889/31250)⟩, ⟨16, true, (155121/1000000)⟩, ⟨49, true, (19369/50000)⟩, ⟨379, true, (35809/250000)⟩, ⟨359, true, (38541/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [45, 31, 38, 6, 44, 33, 20], ⟨479, true, (1387/12500)⟩⟩, ⟨.polynomial 17, [63, 3, 15], ⟨34, true, (350967/1000000)⟩⟩, ⟨.polynomial 18, [64, 6, 42], ⟨13, true, (341121/1000000)⟩⟩, ⟨.polynomial 19, [3, 55, 33], ⟨69, true, (39469/125000)⟩⟩, ⟨.polynomial 20, [13, 10, 35], ⟨139, true, (199487/500000)⟩⟩, ⟨.polynomial 21, [6, 41, 39], ⟨145, true, (11829/40000)⟩⟩, ⟨.polynomial 22, [42, 5, 37], ⟨149, true, (928/3125)⟩⟩, ⟨.polynomial 23, [1], ⟨134, false, (28171/40000)⟩⟩]
def state2 : List Endpoint := [⟨134, false, (28171/40000)⟩, ⟨149, true, (928/3125)⟩, ⟨145, true, (11829/40000)⟩, ⟨139, true, (199487/500000)⟩, ⟨69, true, (39469/125000)⟩, ⟨13, true, (341121/1000000)⟩, ⟨34, true, (350967/1000000)⟩, ⟨479, true, (1387/12500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [35, 48, 12, 70, 6, 52], ⟨346, true, (58029/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [36, 49, 13, 71, 69, 4], ⟨369, true, (9991/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [37, 50, 14, 72, 69, 55, 4], ⟨456, true, (187979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [38, 51, 15, 73, 16, 53, 4], ⟨469, true, (52593/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [36, 42, 64, 12, 72, 2], ⟨379, true, (73121/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [37, 43, 65, 13, 18, 1], ⟨479, true, (55693/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [37, 5, 61, 64, 24, 23, 50], ⟨167, true, (28547/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [37, 28, 18, 65, 81, 12, 73], ⟨16, true, (159099/1000000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (159099/1000000)⟩, ⟨167, true, (28547/250000)⟩, ⟨479, true, (55693/500000)⟩, ⟨379, true, (73121/500000)⟩, ⟨469, true, (52593/200000)⟩, ⟨456, true, (187979/1000000)⟩, ⟨369, true, (9991/62500)⟩, ⟨346, true, (58029/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [35, 47, 3, 25, 61, 10, 53], ⟨457, true, (143151/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [35, 51, 53, 0, 62, 37], ⟨357, false, (13611/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [35, 49, 4, 54, 16, 15, 78], ⟨37, true, (12671/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [36, 50, 5, 55, 21, 3, 15], ⟨67, true, (90697/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [36, 50, 51, 5, 14, 9, 57], ⟨457, true, (14589/100000)⟩⟩, ⟨.polynomial 24, [83, 23, 12], ⟨34, true, (359147/1000000)⟩⟩, ⟨.polynomial 25, [84, 6, 62], ⟨13, true, (345099/1000000)⟩⟩, ⟨.polynomial 26, [3, 75, 53], ⟨69, true, (183697/500000)⟩⟩]
def state4 : List Endpoint := [⟨69, true, (183697/500000)⟩, ⟨13, true, (345099/1000000)⟩, ⟨34, true, (359147/1000000)⟩, ⟨457, true, (14589/100000)⟩, ⟨67, true, (90697/500000)⟩, ⟨37, true, (12671/31250)⟩, ⟨357, false, (13611/25000)⟩, ⟨457, true, (143151/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨69, true, (183697/500000)⟩, ⟨13, true, (345099/1000000)⟩, ⟨34, true, (359147/1000000)⟩, ⟨457, true, (14589/100000)⟩, ⟨67, true, (90697/500000)⟩, ⟨37, true, (12671/31250)⟩, ⟨357, false, (13611/25000)⟩, ⟨379, true, (73121/500000)⟩, ⟨456, true, (187979/1000000)⟩, ⟨346, true, (58029/500000)⟩, ⟨134, false, (28171/40000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨356, true, (77943/500000)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 11, 13, 15, 16, 33, 34, 37, 40, 41, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [39, 36, 9], ⟨234, true, (151029/500000)⟩⟩, ⟨.polynomial 28, [12, 8, 26], ⟨139, true, (20099/50000)⟩⟩, ⟨.polynomial 29, [5, 30, 29], ⟨145, true, (33189/100000)⟩⟩, ⟨.polynomial 1, [5, 33, 52, 37, 24], ⟨346, true, (58627/500000)⟩⟩, ⟨.polynomial 3, [53, 2, 51, 34, 25], ⟨369, true, (20037/125000)⟩⟩, ⟨.polynomial 30, [4, 2, 42, 40, 15], ⟨245, true, (121459/500000)⟩⟩, ⟨.polynomial 31, [11, 33, 50, 17, 12], ⟨17, true, (4853/50000)⟩⟩, ⟨.polynomial 9, [54, 31, 47, 2, 26], ⟨379, true, (146317/1000000)⟩⟩]
def state5 : List Endpoint := [⟨379, true, (146317/1000000)⟩, ⟨17, true, (4853/50000)⟩, ⟨245, true, (121459/500000)⟩, ⟨369, true, (20037/125000)⟩, ⟨346, true, (58627/500000)⟩, ⟨145, true, (33189/100000)⟩, ⟨139, true, (20099/50000)⟩, ⟨234, true, (151029/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [2, 57, 16, 62, 44, 58, 31], ⟨256, true, (124807/1000000)⟩⟩, ⟨.polynomial 33, [44, 2, 6, 14, 43, 53, 25], ⟨47, true, (2781/12500)⟩⟩, ⟨.polynomial 11, [11, 46, 40, 63, 59, 47, 28], ⟨16, true, (41543/250000)⟩⟩, ⟨.polynomial 34, [42, 62, 56, 50, 12, 2, 33], ⟨126, true, (1389/10000)⟩⟩, ⟨.polynomial 35, [47, 0, 9, 51, 43, 48, 22], ⟨256, true, (35763/250000)⟩⟩, ⟨.polynomial 13, [66, 8, 49, 60, 64, 45, 30], ⟨46, true, (77077/500000)⟩⟩, ⟨.polynomial 16, [49, 39, 11, 6, 48, 40, 30], ⟨479, true, (15129/125000)⟩⟩, ⟨.polynomial 17, [64, 1, 11], ⟨34, true, (45551/125000)⟩⟩]
def state6 : List Endpoint := [⟨34, true, (45551/125000)⟩, ⟨479, true, (15129/125000)⟩, ⟨46, true, (77077/500000)⟩, ⟨256, true, (35763/250000)⟩, ⟨126, true, (1389/10000)⟩, ⟨16, true, (41543/250000)⟩, ⟨47, true, (2781/12500)⟩, ⟨256, true, (124807/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [65, 5, 46], ⟨13, true, (88043/250000)⟩⟩, ⟨.polynomial 36, [66, 37, 17], ⟨369, false, (357823/1000000)⟩⟩, ⟨.polynomial 37, [8, 58, 3], ⟨49, true, (13641/31250)⟩⟩, ⟨.polynomial 38, [63, 12, 46], ⟨15, true, (14153/50000)⟩⟩, ⟨.polynomial 20, [31, 12, 45], ⟨139, true, (80411/200000)⟩⟩, ⟨.polynomial 22, [49, 6, 46], ⟨149, true, (38379/125000)⟩⟩, ⟨.polynomial 23, [19], ⟨134, false, (66811/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [44, 53, 12, 72, 7, 57], ⟨346, true, (14753/125000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (14753/125000)⟩, ⟨134, false, (66811/100000)⟩, ⟨149, true, (38379/125000)⟩, ⟨139, true, (80411/200000)⟩, ⟨15, true, (14153/50000)⟩, ⟨49, true, (13641/31250)⟩, ⟨369, false, (357823/1000000)⟩, ⟨13, true, (88043/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [45, 54, 13, 73, 71, 3], ⟨369, true, (80153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [46, 55, 14, 74, 71, 60, 22], ⟨456, true, (48317/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [47, 56, 15, 75, 7, 58, 4], ⟨469, true, (33953/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [47, 2, 27, 76, 10, 69], ⟨16, true, (84351/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [47, 52, 68, 32, 75, 3], ⟨379, true, (146319/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [48, 53, 69, 33, 10, 2], ⟨479, true, (30321/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [48, 6, 66, 69, 42, 41, 58], ⟨167, true, (114349/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [46, 56, 1, 59, 15, 14, 78], ⟨37, true, (414987/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (414987/1000000)⟩, ⟨167, true, (114349/1000000)⟩, ⟨479, true, (30321/250000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨16, true, (84351/500000)⟩, ⟨469, true, (33953/125000)⟩, ⟨456, true, (48317/250000)⟩, ⟨369, true, (80153/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [47, 57, 2, 60, 18, 4, 32], ⟨67, true, (195351/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [47, 57, 58, 2, 30, 7, 62], ⟨457, true, (30651/200000)⟩⟩, ⟨.polynomial 24, [83, 20, 10], ⟨34, true, (182589/500000)⟩⟩, ⟨.polynomial 25, [84, 7, 65], ⟨13, true, (177351/500000)⟩⟩, ⟨.polynomial 26, [3, 76, 60], ⟨69, true, (381351/1000000)⟩⟩, ⟨.polynomial 28, [48, 8, 62], ⟨139, true, (402057/1000000)⟩⟩, ⟨.polynomial 29, [4, 66, 65], ⟨145, true, (67851/200000)⟩⟩, ⟨.polynomial 39, [8, 64, 63], ⟨169, true, (300349/1000000)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (300349/1000000)⟩, ⟨145, true, (67851/200000)⟩, ⟨139, true, (402057/1000000)⟩, ⟨69, true, (381351/1000000)⟩, ⟨13, true, (177351/500000)⟩, ⟨34, true, (182589/500000)⟩, ⟨457, true, (30651/200000)⟩, ⟨67, true, (195351/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨169, true, (300349/1000000)⟩, ⟨145, true, (67851/200000)⟩, ⟨139, true, (402057/1000000)⟩, ⟨69, true, (381351/1000000)⟩, ⟨13, true, (177351/500000)⟩, ⟨34, true, (182589/500000)⟩, ⟨67, true, (195351/1000000)⟩, ⟨37, true, (414987/1000000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨134, false, (66811/100000)⟩, ⟨15, true, (14153/50000)⟩, ⟨369, false, (357823/1000000)⟩, ⟨256, true, (35763/250000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨356, true, (77943/500000)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨239, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 11, 17, 20, 22, 27, 46, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [5, 33, 50, 37, 24], ⟨346, true, (118137/1000000)⟩⟩, ⟨.polynomial 3, [51, 3, 49, 34, 25], ⟨369, true, (160307/1000000)⟩⟩, ⟨.polynomial 40, [52, 2, 5, 35, 13], ⟨16, true, (177177/1000000)⟩⟩, ⟨.polynomial 31, [10, 33, 49, 17, 16], ⟨17, true, (19737/200000)⟩⟩, ⟨.polynomial 33, [42, 0, 5, 11, 41, 50, 23], ⟨47, true, (230037/1000000)⟩⟩, ⟨.polynomial 34, [39, 56, 15, 46, 9, 17, 30], ⟨126, true, (148327/1000000)⟩⟩, ⟨.polynomial 35, [44, 0, 7, 47, 40, 45, 15], ⟨256, true, (30777/200000)⟩⟩, ⟨.polynomial 13, [60, 5, 46, 55, 58, 42, 27], ⟨46, true, (38539/250000)⟩⟩]
def state10 : List Endpoint := [⟨46, true, (38539/250000)⟩, ⟨256, true, (30777/200000)⟩, ⟨126, true, (148327/1000000)⟩, ⟨47, true, (230037/1000000)⟩, ⟨17, true, (19737/200000)⟩, ⟨16, true, (177177/1000000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨346, true, (118137/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [46, 36, 9, 16, 45, 37, 27], ⟨479, true, (24459/200000)⟩⟩, ⟨.polynomial 17, [59, 1, 8], ⟨34, true, (365293/1000000)⟩⟩, ⟨.polynomial 18, [60, 7, 43], ⟨13, true, (363177/1000000)⟩⟩, ⟨.polynomial 36, [61, 34, 14], ⟨369, false, (171933/500000)⟩⟩, ⟨.polynomial 37, [7, 54, 3], ⟨49, true, (111333/250000)⟩⟩, ⟨.polynomial 38, [59, 9, 43], ⟨15, true, (56937/200000)⟩⟩, ⟨.polynomial 22, [45, 5, 42], ⟨149, true, (61659/200000)⟩⟩, ⟨.polynomial 23, [16], ⟨134, false, (132149/200000)⟩⟩]
def state11 : List Endpoint := [⟨134, false, (132149/200000)⟩, ⟨149, true, (61659/200000)⟩, ⟨15, true, (56937/200000)⟩, ⟨49, true, (111333/250000)⟩, ⟨369, false, (171933/500000)⟩, ⟨13, true, (363177/1000000)⟩, ⟨34, true, (365293/1000000)⟩, ⟨479, true, (24459/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [40, 49, 13, 66, 6, 53], ⟨346, true, (118153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [41, 50, 14, 67, 64, 55, 18], ⟨456, true, (38869/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [42, 51, 15, 68, 5, 53, 3], ⟨469, true, (136549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [42, 17, 22, 69, 8, 63], ⟨16, true, (89919/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [42, 47, 62, 26, 7, 1], ⟨479, true, (123047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [42, 4, 60, 62, 36, 35, 52], ⟨167, true, (2859/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [40, 50, 1, 53, 12, 11, 70], ⟨37, true, (105561/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [41, 51, 2, 54, 15, 3, 26], ⟨67, true, (200491/1000000)⟩⟩]
def state12 : List Endpoint := [⟨67, true, (200491/1000000)⟩, ⟨37, true, (105561/250000)⟩, ⟨167, true, (2859/25000)⟩, ⟨479, true, (123047/1000000)⟩, ⟨16, true, (89919/500000)⟩, ⟨469, true, (136549/500000)⟩, ⟨456, true, (38869/200000)⟩, ⟨346, true, (118153/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [41, 51, 52, 2, 25, 6, 56], ⟨457, true, (77377/500000)⟩⟩, ⟨.polynomial 24, [75, 17, 8], ⟨34, true, (365309/1000000)⟩⟩, ⟨.polynomial 25, [76, 6, 59], ⟨13, true, (182919/500000)⟩⟩, ⟨.polynomial 41, [22, 69, 6], ⟨49, true, (111521/250000)⟩⟩, ⟨.polynomial 26, [4, 70, 55], ⟨69, true, (386491/1000000)⟩⟩, ⟨.polynomial 29, [4, 60, 59], ⟨145, true, (170377/500000)⟩⟩, ⟨.polynomial 39, [8, 58, 57], ⟨169, true, (7509/25000)⟩⟩, ⟨.polynomial 1, [5, 64, 81, 68, 55], ⟨346, true, (29539/250000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (29539/250000)⟩, ⟨169, true, (7509/25000)⟩, ⟨145, true, (170377/500000)⟩, ⟨69, true, (386491/1000000)⟩, ⟨49, true, (111521/250000)⟩, ⟨13, true, (182919/500000)⟩, ⟨34, true, (365309/1000000)⟩, ⟨457, true, (77377/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨346, true, (29539/250000)⟩, ⟨169, true, (7509/25000)⟩, ⟨145, true, (170377/500000)⟩, ⟨69, true, (386491/1000000)⟩, ⟨49, true, (111521/250000)⟩, ⟨13, true, (182919/500000)⟩, ⟨67, true, (200491/1000000)⟩, ⟨37, true, (105561/250000)⟩, ⟨167, true, (2859/25000)⟩, ⟨469, true, (136549/500000)⟩, ⟨134, false, (132149/200000)⟩, ⟨15, true, (56937/200000)⟩, ⟨369, false, (171933/500000)⟩, ⟨46, true, (38539/250000)⟩, ⟨256, true, (30777/200000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨139, true, (402057/1000000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨356, true, (77943/500000)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 16, 18, 20, 24, 25, 30, 34, 40, 45, 46, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [51, 1, 3, 34, 12], ⟨16, true, (185761/1000000)⟩⟩, ⟨.polynomial 31, [8, 32, 48, 20, 19], ⟨17, true, (3997/40000)⟩⟩, ⟨.polynomial 42, [6, 31, 45, 11, 26], ⟨479, true, (15397/125000)⟩⟩, ⟨.polynomial 33, [42, 1, 5, 10, 41, 50, 26], ⟨47, true, (1871/8000)⟩⟩, ⟨.polynomial 34, [39, 56, 15, 46, 9, 18, 31], ⟨126, true, (38753/250000)⟩⟩, ⟨.polynomial 35, [44, 0, 7, 47, 40, 45, 15], ⟨256, true, (39323/250000)⟩⟩, ⟨.polynomial 17, [57, 19, 6], ⟨34, true, (5708/15625)⟩⟩, ⟨.polynomial 18, [58, 6, 41], ⟨13, true, (371761/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (371761/1000000)⟩, ⟨34, true, (5708/15625)⟩, ⟨256, true, (39323/250000)⟩, ⟨126, true, (38753/250000)⟩, ⟨47, true, (1871/8000)⟩, ⟨479, true, (15397/125000)⟩, ⟨17, true, (3997/40000)⟩, ⟨16, true, (185761/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [59, 33, 11], ⟨369, false, (169363/500000)⟩⟩, ⟨.polynomial 37, [5, 52, 6], ⟨49, true, (450051/1000000)⟩⟩, ⟨.polynomial 38, [57, 8, 41], ⟨15, true, (11437/40000)⟩⟩, ⟨.polynomial 43, [53, 51, 11], ⟨234, true, (76039/250000)⟩⟩, ⟨.polynomial 22, [44, 9, 42], ⟨149, true, (38647/125000)⟩⟩, ⟨.polynomial 23, [15], ⟨134, false, (329623/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 48, 13, 65, 62, 53, 16], ⟨456, true, (38913/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [41, 49, 14, 66, 5, 51, 2], ⟨469, true, (136959/500000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (136959/500000)⟩, ⟨456, true, (38913/200000)⟩, ⟨134, false, (329623/500000)⟩, ⟨149, true, (38647/125000)⟩, ⟨234, true, (76039/250000)⟩, ⟨15, true, (11437/40000)⟩, ⟨49, true, (450051/1000000)⟩, ⟨369, false, (169363/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,1, true⟩, [41, 31, 19, 67, 8, 61], ⟨16, true, (93087/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [41, 46, 60, 23, 7, 1], ⟨479, true, (30999/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [40, 48, 0, 50, 11, 10, 67], ⟨37, true, (8503/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [41, 49, 1, 51, 32, 2, 22], ⟨67, true, (50737/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [41, 49, 50, 28, 22, 5, 53], ⟨457, true, (7753/50000)⟩⟩, ⟨.polynomial 25, [72, 4, 55], ⟨13, true, (186087/500000)⟩⟩, ⟨.polynomial 41, [18, 65, 4], ⟨49, true, (450871/1000000)⟩⟩, ⟨.polynomial 26, [3, 66, 52], ⟨69, true, (97237/250000)⟩⟩]
def state16 : List Endpoint := [⟨69, true, (97237/250000)⟩, ⟨49, true, (450871/1000000)⟩, ⟨13, true, (186087/500000)⟩, ⟨457, true, (7753/50000)⟩, ⟨67, true, (50737/250000)⟩, ⟨37, true, (8503/20000)⟩, ⟨479, true, (30999/250000)⟩, ⟨16, true, (93087/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [3, 56, 55], ⟨145, true, (17053/50000)⟩⟩, ⟨.polynomial 40, [76, 26, 1, 59, 16], ⟨16, true, (37851/200000)⟩⟩, ⟨.polynomial 31, [7, 57, 73, 45, 44], ⟨17, true, (100421/1000000)⟩⟩, ⟨.polynomial 42, [4, 56, 70, 11, 51], ⟨479, true, (15517/125000)⟩⟩, ⟨.polynomial 33, [67, 1, 3, 9, 66, 75, 51], ⟨47, true, (235273/1000000)⟩⟩, ⟨.polynomial 34, [64, 81, 18, 71, 7, 23, 56], ⟨126, true, (6311/40000)⟩⟩, ⟨.polynomial 35, [69, 0, 5, 72, 65, 70, 16], ⟨256, true, (79153/500000)⟩⟩, ⟨.polynomial 18, [82, 5, 65], ⟨13, true, (75051/200000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (75051/200000)⟩, ⟨256, true, (79153/500000)⟩, ⟨126, true, (6311/40000)⟩, ⟨47, true, (235273/1000000)⟩, ⟨479, true, (15517/125000)⟩, ⟨17, true, (100421/1000000)⟩, ⟨16, true, (37851/200000)⟩, ⟨145, true, (17053/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨13, true, (75051/200000)⟩, ⟨256, true, (79153/500000)⟩, ⟨47, true, (235273/1000000)⟩, ⟨479, true, (15517/125000)⟩, ⟨17, true, (100421/1000000)⟩, ⟨16, true, (37851/200000)⟩, ⟨145, true, (17053/50000)⟩, ⟨69, true, (97237/250000)⟩, ⟨67, true, (50737/250000)⟩, ⟨234, true, (76039/250000)⟩, ⟨34, true, (5708/15625)⟩, ⟨169, true, (7509/25000)⟩, ⟨167, true, (2859/25000)⟩, ⟨46, true, (38539/250000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨139, true, (402057/1000000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨356, true, (77943/500000)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 8, 12, 20, 25, 33, 40, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 36, [50, 24, 7], ⟨369, false, (336269/1000000)⟩⟩, ⟨.polynomial 37, [3, 43, 4], ⟨49, true, (452409/1000000)⟩⟩, ⟨.polynomial 38, [48, 6, 32], ⟨15, true, (286421/1000000)⟩⟩, ⟨.polynomial 22, [34, 6, 32], ⟨149, true, (38767/125000)⟩⟩, ⟨.polynomial 23, [10], ⟨134, false, (32947/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [30, 38, 10, 55, 52, 43, 11], ⟨456, true, (194609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [31, 39, 11, 56, 4, 41, 2], ⟨469, true, (274403/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [30, 35, 49, 15, 5, 0], ⟨479, true, (124483/1000000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (124483/1000000)⟩, ⟨469, true, (274403/1000000)⟩, ⟨456, true, (194609/1000000)⟩, ⟨134, false, (32947/50000)⟩, ⟨149, true, (38767/125000)⟩, ⟨15, true, (286421/1000000)⟩, ⟨49, true, (452409/1000000)⟩, ⟨369, false, (336269/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [29, 37, 0, 39, 18, 8, 56], ⟨37, true, (212993/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [30, 38, 1, 40, 22, 14, 16], ⟨67, true, (102073/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [30, 38, 39, 22, 16, 4, 42], ⟨457, true, (77561/500000)⟩⟩, ⟨.polynomial 41, [13, 53, 3], ⟨49, true, (113189/250000)⟩⟩, ⟨.polynomial 26, [2, 54, 40], ⟨69, true, (195073/500000)⟩⟩, ⟨.polynomial 29, [2, 44, 43], ⟨145, true, (170561/500000)⟩⟩, ⟨.polynomial 40, [64, 25, 1, 47, 13], ⟨16, true, (190969/1000000)⟩⟩, ⟨.polynomial 31, [6, 45, 61, 33, 32], ⟨17, true, (25141/250000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (25141/250000)⟩, ⟨16, true, (190969/1000000)⟩, ⟨145, true, (170561/500000)⟩, ⟨69, true, (195073/500000)⟩, ⟨49, true, (113189/250000)⟩, ⟨457, true, (77561/500000)⟩, ⟨67, true, (102073/500000)⟩, ⟨37, true, (212993/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [4, 44, 58, 9, 39], ⟨479, true, (62271/500000)⟩⟩, ⟨.polynomial 33, [55, 1, 3, 8, 54, 63, 39], ⟨47, true, (117831/500000)⟩⟩, ⟨.polynomial 34, [52, 69, 15, 59, 18, 19, 44], ⟨126, true, (79421/500000)⟩⟩, ⟨.polynomial 35, [57, 0, 5, 60, 53, 58, 14], ⟨256, true, (1269/8000)⟩⟩, ⟨.polynomial 18, [70, 5, 53], ⟨13, true, (376969/1000000)⟩⟩, ⟨.polynomial 36, [71, 45, 8], ⟨369, false, (335071/1000000)⟩⟩, ⟨.polynomial 37, [4, 64, 5], ⟨49, true, (113301/250000)⟩⟩, ⟨.polynomial 38, [69, 7, 53], ⟨15, true, (71641/250000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (71641/250000)⟩, ⟨49, true, (113301/250000)⟩, ⟨369, false, (335071/1000000)⟩, ⟨13, true, (376969/1000000)⟩, ⟨256, true, (1269/8000)⟩, ⟨126, true, (79421/500000)⟩, ⟨47, true, (117831/500000)⟩, ⟨479, true, (62271/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 22, [55, 7, 53], ⟨149, true, (155271/500000)⟩⟩, ⟨.polynomial 23, [11], ⟨134, false, (329439/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 59, 11, 76, 73, 64, 12], ⟨456, true, (97309/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [52, 60, 12, 77, 4, 62, 2], ⟨469, true, (137289/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [51, 56, 70, 18, 5, 0], ⟨479, true, (124649/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [50, 58, 0, 60, 39, 8, 77], ⟨37, true, (426397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 59, 1, 61, 43, 15, 17], ⟨67, true, (204777/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [51, 59, 60, 43, 17, 4, 63], ⟨457, true, (31027/200000)⟩⟩]
def state21 : List Endpoint := [⟨457, true, (31027/200000)⟩, ⟨67, true, (204777/1000000)⟩, ⟨37, true, (426397/1000000)⟩, ⟨479, true, (124649/1000000)⟩, ⟨469, true, (137289/500000)⟩, ⟨456, true, (97309/500000)⟩, ⟨134, false, (329439/500000)⟩, ⟨149, true, (155271/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [14, 74, 3], ⟨49, true, (453311/1000000)⟩⟩, ⟨.polynomial 26, [2, 75, 61], ⟨69, true, (390777/1000000)⟩⟩, ⟨.polynomial 29, [2, 65, 64], ⟨145, true, (68227/200000)⟩⟩, ⟨.polynomial 40, [85, 46, 1, 68, 13], ⟨16, true, (191827/1000000)⟩⟩, ⟨.polynomial 31, [6, 66, 82, 54, 53], ⟨17, true, (50317/500000)⟩⟩, ⟨.polynomial 42, [4, 65, 79, 9, 60], ⟨479, true, (124667/1000000)⟩⟩, ⟨.polynomial 33, [76, 1, 3, 8, 75, 84, 60], ⟨47, true, (47169/200000)⟩⟩, ⟨.polynomial 34, [73, 90, 15, 80, 18, 19, 65], ⟨126, true, (159317/1000000)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (159317/1000000)⟩, ⟨47, true, (47169/200000)⟩, ⟨479, true, (124667/1000000)⟩, ⟨17, true, (50317/500000)⟩, ⟨16, true, (191827/1000000)⟩, ⟨145, true, (68227/200000)⟩, ⟨69, true, (390777/1000000)⟩, ⟨49, true, (453311/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨126, true, (159317/1000000)⟩, ⟨47, true, (47169/200000)⟩, ⟨479, true, (124667/1000000)⟩, ⟨17, true, (50317/500000)⟩, ⟨16, true, (191827/1000000)⟩, ⟨145, true, (68227/200000)⟩, ⟨69, true, (390777/1000000)⟩, ⟨67, true, (204777/1000000)⟩, ⟨134, false, (329439/500000)⟩, ⟨234, true, (76039/250000)⟩, ⟨34, true, (5708/15625)⟩, ⟨169, true, (7509/25000)⟩, ⟨167, true, (2859/25000)⟩, ⟨46, true, (38539/250000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨139, true, (402057/1000000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨356, true, (77943/500000)⟩, ⟨169, false, (10469386617/20000000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 9, 14, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [38, 0, 5, 41, 34, 39, 8], ⟨256, true, (158747/1000000)⟩⟩, ⟨.polynomial 18, [51, 5, 34], ⟨13, true, (377827/1000000)⟩⟩, ⟨.polynomial 36, [52, 26, 8], ⟨369, false, (8361/25000)⟩⟩, ⟨.polynomial 37, [4, 45, 5], ⟨49, true, (56689/125000)⟩⟩, ⟨.polynomial 38, [50, 7, 34], ⟨15, true, (143317/500000)⟩⟩, ⟨.polynomial 22, [36, 7, 34], ⟨149, true, (310667/1000000)⟩⟩, ⟨.polynomial 23, [11], ⟨134, false, (131773/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [32, 40, 11, 57, 54, 45, 12], ⟨456, true, (9731/50000)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (9731/50000)⟩, ⟨134, false, (131773/200000)⟩, ⟨149, true, (310667/1000000)⟩, ⟨15, true, (143317/500000)⟩, ⟨49, true, (56689/125000)⟩, ⟨369, false, (8361/25000)⟩, ⟨13, true, (377827/1000000)⟩, ⟨256, true, (158747/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [33, 41, 12, 58, 4, 43, 2], ⟨469, true, (137321/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [32, 37, 51, 16, 5, 0], ⟨479, true, (15589/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [31, 39, 0, 41, 20, 8, 58], ⟨37, true, (213301/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [32, 40, 1, 42, 24, 15, 17], ⟨67, true, (205097/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [32, 40, 41, 24, 17, 4, 44], ⟨457, true, (155137/1000000)⟩⟩, ⟨.polynomial 41, [14, 55, 3], ⟨49, true, (453557/1000000)⟩⟩, ⟨.polynomial 26, [2, 56, 42], ⟨69, true, (391097/1000000)⟩⟩, ⟨.polynomial 29, [2, 46, 45], ⟨145, true, (341137/1000000)⟩⟩]
def state24 : List Endpoint := [⟨145, true, (341137/1000000)⟩, ⟨69, true, (391097/1000000)⟩, ⟨49, true, (453557/1000000)⟩, ⟨457, true, (155137/1000000)⟩, ⟨67, true, (205097/1000000)⟩, ⟨37, true, (213301/500000)⟩, ⟨479, true, (15589/125000)⟩, ⟨469, true, (137321/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [66, 27, 1, 49, 13], ⟨16, true, (96139/500000)⟩⟩, ⟨.polynomial 31, [6, 47, 63, 35, 34], ⟨17, true, (100669/1000000)⟩⟩, ⟨.polynomial 42, [4, 46, 60, 9, 41], ⟨479, true, (1559/12500)⟩⟩, ⟨.polynomial 33, [57, 1, 3, 8, 56, 65, 41], ⟨47, true, (117967/500000)⟩⟩, ⟨.polynomial 34, [54, 71, 15, 61, 18, 19, 46], ⟨126, true, (79769/500000)⟩⟩, ⟨.polynomial 35, [59, 0, 5, 62, 55, 60, 14], ⟨256, true, (397/2500)⟩⟩, ⟨.polynomial 18, [72, 5, 55], ⟨13, true, (189139/500000)⟩⟩, ⟨.polynomial 36, [73, 47, 8], ⟨369, false, (8353/25000)⟩⟩]
def state25 : List Endpoint := [⟨369, false, (8353/25000)⟩, ⟨13, true, (189139/500000)⟩, ⟨256, true, (397/2500)⟩, ⟨126, true, (79769/500000)⟩, ⟨47, true, (117967/500000)⟩, ⟨479, true, (1559/12500)⟩, ⟨17, true, (100669/1000000)⟩, ⟨16, true, (96139/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [4, 66, 5], ⟨49, true, (226827/500000)⟩⟩, ⟨.polynomial 38, [71, 7, 55], ⟨15, true, (286669/1000000)⟩⟩, ⟨.polynomial 22, [57, 7, 55], ⟨149, true, (971/3125)⟩⟩, ⟨.polynomial 23, [11], ⟨134, false, (658863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [53, 61, 11, 78, 75, 66, 12], ⟨456, true, (194621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [54, 62, 12, 79, 4, 64, 2], ⟨469, true, (27467/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [53, 58, 72, 18, 5, 0], ⟨479, true, (124741/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [52, 60, 0, 62, 41, 8, 79], ⟨37, true, (42671/100000)⟩⟩]
def state26 : List Endpoint := [⟨37, true, (42671/100000)⟩, ⟨479, true, (124741/1000000)⟩, ⟨469, true, (27467/100000)⟩, ⟨456, true, (194621/1000000)⟩, ⟨134, false, (658863/1000000)⟩, ⟨149, true, (971/3125)⟩, ⟨15, true, (286669/1000000)⟩, ⟨49, true, (226827/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [53, 61, 1, 63, 45, 15, 17], ⟨67, true, (205263/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [53, 61, 62, 45, 17, 4, 65], ⟨457, true, (77569/500000)⟩⟩, ⟨.polynomial 41, [14, 76, 3], ⟨49, true, (18147/40000)⟩⟩, ⟨.polynomial 26, [2, 77, 63], ⟨69, true, (391263/1000000)⟩⟩, ⟨.polynomial 29, [2, 67, 66], ⟨145, true, (170569/500000)⟩⟩, ⟨.polynomial 40, [87, 48, 1, 70, 13], ⟨16, true, (48127/250000)⟩⟩, ⟨.polynomial 31, [6, 68, 84, 56, 55], ⟨17, true, (6293/62500)⟩⟩, ⟨.polynomial 42, [4, 67, 81, 9, 62], ⟨479, true, (24949/200000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (24949/200000)⟩, ⟨17, true, (6293/62500)⟩, ⟨16, true, (48127/250000)⟩, ⟨145, true, (170569/500000)⟩, ⟨69, true, (391263/1000000)⟩, ⟨49, true, (18147/40000)⟩, ⟨457, true, (77569/500000)⟩, ⟨67, true, (205263/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨479, true, (24949/200000)⟩, ⟨17, true, (6293/62500)⟩, ⟨16, true, (48127/250000)⟩, ⟨145, true, (170569/500000)⟩, ⟨69, true, (391263/1000000)⟩, ⟨67, true, (205263/1000000)⟩, ⟨37, true, (42671/100000)⟩, ⟨134, false, (658863/1000000)⟩, ⟨15, true, (286669/1000000)⟩, ⟨13, true, (189139/500000)⟩, ⟨256, true, (397/2500)⟩, ⟨234, true, (76039/250000)⟩, ⟨34, true, (5708/15625)⟩, ⟨169, true, (7509/25000)⟩, ⟨46, true, (38539/250000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨139, true, (402057/1000000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨357, false, (13611/25000)⟩, ⟨137, true, (81369/500000)⟩, ⟨356, true, (77943/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨135, false, (426847/500000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨39, false, (900038281479/1100000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 7, 8, 12, 14, 17, 18, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 33, [37, 1, 3, 6, 36, 45, 22], ⟨47, true, (235981/1000000)⟩⟩, ⟨.polynomial 34, [34, 50, 9, 41, 10, 11, 27], ⟨126, true, (159649/1000000)⟩⟩, ⟨.polynomial 35, [39, 0, 5, 42, 35, 40, 9], ⟨256, true, (6353/40000)⟩⟩, ⟨.polynomial 18, [51, 5, 35], ⟨13, true, (94627/250000)⟩⟩, ⟨.polynomial 36, [52, 28, 8], ⟨369, false, (166977/500000)⟩⟩, ⟨.polynomial 37, [4, 46, 5], ⟨49, true, (226863/500000)⟩⟩, ⟨.polynomial 38, [51, 7, 36], ⟨15, true, (8959/31250)⟩⟩, ⟨.polynomial 22, [38, 7, 36], ⟨149, true, (62149/200000)⟩⟩]
def state28 : List Endpoint := [⟨149, true, (62149/200000)⟩, ⟨15, true, (8959/31250)⟩, ⟨49, true, (226863/500000)⟩, ⟨369, false, (166977/500000)⟩, ⟨13, true, (94627/250000)⟩, ⟨256, true, (6353/40000)⟩, ⟨126, true, (159649/1000000)⟩, ⟨47, true, (235981/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [11], ⟨134, false, (329431/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [34, 41, 11, 57, 3, 43, 1], ⟨469, true, (68671/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [33, 38, 51, 15, 4, 0], ⟨479, true, (31189/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [32, 40, 0, 42, 23, 7, 57], ⟨37, true, (85353/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [33, 41, 1, 43, 26, 14, 16], ⟨67, true, (205349/1000000)⟩⟩, ⟨.polynomial 41, [12, 54, 2], ⟨49, true, (453737/1000000)⟩⟩, ⟨.polynomial 26, [1, 55, 42], ⟨69, true, (391349/1000000)⟩⟩, ⟨.polynomial 40, [63, 28, 0, 47, 10], ⟨16, true, (48157/250000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (48157/250000)⟩, ⟨69, true, (391349/1000000)⟩, ⟨49, true, (453737/1000000)⟩, ⟨67, true, (205349/1000000)⟩, ⟨37, true, (85353/200000)⟩, ⟨479, true, (31189/250000)⟩, ⟨469, true, (68671/250000)⟩, ⟨134, false, (329431/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [4, 46, 61, 35, 34], ⟨17, true, (100697/1000000)⟩⟩, ⟨.polynomial 42, [3, 45, 58, 7, 40], ⟨479, true, (62379/500000)⟩⟩, ⟨.polynomial 33, [55, 1, 21, 6, 54, 63, 40], ⟨47, true, (59001/250000)⟩⟩, ⟨.polynomial 44, [53, 68, 5, 59, 65, 57, 46], ⟨269, true, (35687/200000)⟩⟩, ⟨.polynomial 34, [53, 69, 13, 60, 16, 17, 46], ⟨126, true, (31941/200000)⟩⟩, ⟨.polynomial 35, [58, 0, 24, 61, 54, 59, 12], ⟨256, true, (79419/500000)⟩⟩, ⟨.polynomial 18, [70, 6, 54], ⟨13, true, (94657/250000)⟩⟩, ⟨.polynomial 37, [4, 64, 5], ⟨49, true, (226881/500000)⟩⟩]
def state30 : List Endpoint := [⟨49, true, (226881/500000)⟩, ⟨13, true, (94657/250000)⟩, ⟨256, true, (79419/500000)⟩, ⟨126, true, (31941/200000)⟩, ⟨269, true, (35687/200000)⟩, ⟨47, true, (59001/250000)⟩, ⟨479, true, (62379/500000)⟩, ⟨17, true, (100697/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨49, true, (226881/500000)⟩, ⟨13, true, (94657/250000)⟩, ⟨256, true, (79419/500000)⟩, ⟨126, true, (31941/200000)⟩, ⟨269, true, (35687/200000)⟩, ⟨479, true, (62379/500000)⟩, ⟨17, true, (100697/1000000)⟩, ⟨16, true, (48157/250000)⟩, ⟨67, true, (205349/1000000)⟩, ⟨134, false, (329431/500000)⟩, ⟨234, true, (76039/250000)⟩, ⟨169, true, (7509/25000)⟩, ⟨46, true, (38539/250000)⟩, ⟨369, true, (160307/1000000)⟩, ⟨139, true, (402057/1000000)⟩, ⟨379, true, (146319/1000000)⟩, ⟨356, true, (77943/500000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨69, false, (271496910417/500000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 7, 8, 11, 15, 35, 37, 38, 39, 40, 41, 44, 45, 47, 49, 52, 53, 54, 55, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 45, [29, 2, 16], ⟨235, true, (101931/250000)⟩⟩, ⟨.polynomial 46, [30, 5, 14], ⟨239, true, (215871/500000)⟩⟩, ⟨.polynomial 22, [25, 7, 23], ⟨149, true, (155379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [22, 27, 10, 39, 3, 28, 0], ⟨469, true, (68673/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [22, 24, 34, 12, 4, 0], ⟨479, true, (31191/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [22, 26, 0, 28, 32, 8, 9], ⟨267, true, (124033/1000000)⟩⟩]
def state31 : List Endpoint := [⟨267, true, (124033/1000000)⟩, ⟨479, true, (31191/250000)⟩, ⟨469, true, (68673/250000)⟩, ⟨149, true, (155379/500000)⟩, ⟨239, true, (215871/500000)⟩, ⟨235, true, (101931/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-94657/250000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-76039/250000),[])]
def factor8 : Polynomial := [(1,[2]), (-1,[1]), ((-101931/250000),[])]
def factor9 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-215871/500000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((329431/500000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-7509/25000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-48157/250000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-100697/1000000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-124033/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-38539/250000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor35 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-402057/1000000),[])]
def factor36 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-155379/500000),[])]
def factor37 : Polynomial := [(1,[2]),(-1,[4])]
def factor38 : Polynomial := [(1,[4]),(-1,[3])]
def factor39 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-146319/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (94657/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((94657/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (76039/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((76039/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (101931/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((101931/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (215871/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((215871/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨134, false, (329431/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((329431/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (7509/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((7509/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (48157/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((48157/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨17, true, (100697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((100697/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨267, true, (124033/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((124033/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (38539/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((38539/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (402057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((402057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (155379/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((155379/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (146319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((146319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((41239/200000),(351231/1000000)), ((3751/25000),(11333/50000)), ((765749/1000000),(791709/1000000)), ((296457/500000),(61541/100000)), ((647199/1000000),(797453/1000000)), ((716711/1000000),(72911/100000)), ((95943/200000),(50009/100000)), ((41243/250000),(92353/500000)), ((145379/500000),(14213/40000)), ((382861/500000),(193429/250000)), ((967991/1000000),1), ((115417/500000),(315243/1000000)), ((18483/62500),(222991/500000)), ((238117/250000),1)]

def box0 : Box := [((127599/1000000),(107221/250000)), ((24973/200000),(505871/1000000)), ((17783/25000),(426847/500000)), ((212531/500000),(763221/1000000)), ((532911/1000000),(426847/500000)), ((142779/250000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((366321/500000),1), ((127569/1000000),(564127/1000000)), ((24973/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127599/1000000)⟩, ⟨1,1,true,(24973/200000)⟩, ⟨2,2,true,(17783/25000)⟩, ⟨2,13,true,(427253/500000)⟩, ⟨3,0,false,(107221/250000)⟩, ⟨3,5,true,(142779/250000)⟩, ⟨4,12,false,(533887/1000000)⟩, ⟨5,12,true,(24973/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127599/1000000),(107221/250000)), ((24973/200000),(6593/15625)), ((17783/25000),(426847/500000)), ((449757/1000000),(694473/1000000)), ((532911/1000000),(426847/500000)), ((142779/250000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((176287/200000),1), ((127601/1000000),(88213/200000)), ((24973/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup1 : List Cut := [⟨6,11,true,(127601/1000000)⟩, ⟨7,1,false,(227589/500000)⟩, ⟨8,1,false,(44597/100000)⟩, ⟨9,1,false,(6593/15625)⟩, ⟨10,3,true,(449757/1000000)⟩, ⟨10,10,true,(176287/200000)⟩, ⟨10,11,false,(88213/200000)⟩, ⟨11,3,false,(694473/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127599/1000000),(107221/250000)), ((24973/200000),(6593/15625)), ((17783/25000),(426847/500000)), ((449757/1000000),(694473/1000000)), ((532911/1000000),(426847/500000)), ((142779/250000),(872401/1000000)), ((137319/500000),(622227/1000000)), ((127601/1000000),(499167/1000000)), ((135199/1000000),(98321/200000)), ((57877/100000),(418471/500000)), ((176287/200000),1), ((127601/1000000),(88213/200000)), ((24973/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(127601/1000000)⟩, ⟨13,7,false,(254253/500000)⟩, ⟨14,6,true,(258629/1000000)⟩, ⟨15,6,false,(622227/1000000)⟩, ⟨15,7,false,(499167/1000000)⟩, ⟨16,8,true,(135199/1000000)⟩, ⟨17,9,false,(418471/500000)⟩, ⟨18,6,true,(137319/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127599/1000000),(107221/250000)), ((24973/200000),(71001/200000)), ((17783/25000),(426847/500000)), ((449757/1000000),(694473/1000000)), ((532911/1000000),(426847/500000)), ((142779/250000),(872401/1000000)), ((109913/250000),(622227/1000000)), ((71767/500000),(42933/125000)), ((17523/100000),(469939/1000000)), ((151771/250000),(418471/500000)), ((176287/200000),1), ((127601/1000000),(88213/200000)), ((24973/200000),(533887/1000000)), ((427253/500000),1)]
def cutGroup3 : List Cut := [⟨19,8,false,(469939/1000000)⟩, ⟨20,9,true,(151771/250000)⟩, ⟨21,7,true,(71767/500000)⟩, ⟨22,7,false,(87997/200000)⟩, ⟨23,7,false,(42933/125000)⟩, ⟨24,8,true,(17523/100000)⟩, ⟨25,1,false,(71001/200000)⟩, ⟨25,6,true,(109913/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((157517/1000000),(107221/250000)), ((62701/500000),(71001/200000)), ((17783/25000),(417971/500000)), ((449757/1000000),(694473/1000000)), ((532911/1000000),(417971/500000)), ((142779/250000),(869213/1000000)), ((109913/250000),(622227/1000000)), ((71767/500000),(144209/500000)), ((17523/100000),(469939/1000000)), ((151771/250000),(418471/500000)), ((176287/200000),1), ((127601/1000000),(372317/1000000)), ((62701/500000),(533887/1000000)), ((427253/500000),1)]
def cutGroup4 : List Cut := [⟨25,7,false,(144209/500000)⟩, ⟨26,2,false,(417971/500000)⟩, ⟨26,11,false,(372317/1000000)⟩, ⟨27,4,false,(417971/500000)⟩, ⟨28,5,false,(869213/1000000)⟩, ⟨29,12,true,(62701/500000)⟩, ⟨30,1,true,(62701/500000)⟩, ⟨31,0,true,(157517/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((157517/1000000),(208139/500000)), ((130673/1000000),(323323/1000000)), ((144787/200000),(417971/500000)), ((268657/500000),(694473/1000000)), ((110483/200000),(417971/500000)), ((142779/250000),(869213/1000000)), ((109913/250000),(622227/1000000)), ((71767/500000),(144209/500000)), ((17523/100000),(469939/1000000)), ((151771/250000),(418471/500000)), ((176287/200000),1), ((218171/1000000),(372317/1000000)), ((62701/500000),(533887/1000000)), ((887117/1000000),1)]
def cutGroup5 : List Cut := [⟨32,4,true,(110483/200000)⟩, ⟨33,1,false,(323323/1000000)⟩, ⟨33,3,true,(268657/500000)⟩, ⟨1,1,true,(130673/1000000)⟩, ⟨34,11,true,(218171/1000000)⟩, ⟨2,2,true,(144787/200000)⟩, ⟨2,13,true,(887117/1000000)⟩, ⟨3,0,false,(208139/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((157517/1000000),(208139/500000)), ((130673/1000000),(323323/1000000)), ((144787/200000),(402373/500000)), ((69381/125000),(677323/1000000)), ((110483/200000),(417971/500000)), ((152613/250000),(869213/1000000)), ((109913/250000),(622227/1000000)), ((71767/500000),(144209/500000)), ((17523/100000),(469939/1000000)), ((151771/250000),(418471/500000)), ((14759/15625),1), ((218171/1000000),(89399/250000)), ((130673/1000000),(504779/1000000)), ((887117/1000000),1)]
def cutGroup6 : List Cut := [⟨3,5,true,(152613/250000)⟩, ⟨4,12,false,(504779/1000000)⟩, ⟨5,12,true,(130673/1000000)⟩, ⟨10,2,false,(402373/500000)⟩, ⟨10,3,true,(69381/125000)⟩, ⟨10,10,true,(14759/15625)⟩, ⟨10,11,false,(89399/250000)⟩, ⟨11,3,false,(677323/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((157517/1000000),(208139/500000)), ((130673/1000000),(323323/1000000)), ((144787/200000),(402373/500000)), ((69381/125000),(677323/1000000)), ((110483/200000),(417971/500000)), ((152613/250000),(826027/1000000)), ((109913/250000),(552323/1000000)), ((71767/500000),(51837/200000)), ((17523/100000),(83601/200000)), ((170073/250000),(406289/500000)), ((14759/15625),1), ((218171/1000000),(89399/250000)), ((2267/15625),(504779/1000000)), ((893243/1000000),1)]
def cutGroup7 : List Cut := [⟨35,12,true,(2267/15625)⟩, ⟨36,5,false,(826027/1000000)⟩, ⟨36,13,true,(893243/1000000)⟩, ⟨15,6,false,(552323/1000000)⟩, ⟨15,7,false,(51837/200000)⟩, ⟨17,9,false,(406289/500000)⟩, ⟨19,8,false,(83601/200000)⟩, ⟨20,9,true,(170073/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((157517/1000000),(208139/500000)), ((130673/1000000),(11333/50000)), ((144787/200000),(797453/1000000)), ((560689/1000000),(677323/1000000)), ((110483/200000),(402373/500000)), ((152613/250000),(826027/1000000)), ((95943/200000),(552323/1000000)), ((41243/250000),(221543/1000000)), ((200417/1000000),(83601/200000)), ((170073/250000),(406289/500000)), ((14759/15625),1), ((218171/1000000),(89399/250000)), ((2267/15625),(504779/1000000)), ((893243/1000000),1)]
def cutGroup8 : List Cut := [⟨21,7,true,(41243/250000)⟩, ⟨24,8,true,(200417/1000000)⟩, ⟨25,1,false,(11333/50000)⟩, ⟨25,3,true,(560689/1000000)⟩, ⟨25,6,true,(95943/200000)⟩, ⟨25,7,false,(221543/1000000)⟩, ⟨37,4,false,(402373/500000)⟩, ⟨26,2,false,(797453/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((41239/200000),(81061/200000)), ((27823/200000),(11333/50000)), ((144787/200000),(797453/1000000)), ((560689/1000000),(677323/1000000)), ((149357/250000),(797453/1000000)), ((152613/250000),(826027/1000000)), ((95943/200000),(552323/1000000)), ((41243/250000),(221543/1000000)), ((200417/1000000),(83601/200000)), ((170073/250000),(406289/500000)), ((14759/15625),1), ((218171/1000000),(170223/500000)), ((2267/15625),(504779/1000000)), ((893243/1000000),1)]
def cutGroup9 : List Cut := [⟨26,11,false,(170223/500000)⟩, ⟨27,4,false,(797453/1000000)⟩, ⟨30,0,false,(415721/1000000)⟩, ⟨30,1,true,(27823/200000)⟩, ⟨38,4,true,(560689/1000000)⟩, ⟨31,0,true,(41239/200000)⟩, ⟨32,0,false,(81061/200000)⟩, ⟨32,4,true,(149357/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((41239/200000),(88369/250000)), ((3751/25000),(11333/50000)), ((743151/1000000),(797453/1000000)), ((572887/1000000),(677323/1000000)), ((149357/250000),(797453/1000000)), ((616501/1000000),(826027/1000000)), ((95943/200000),(552323/1000000)), ((41243/250000),(221543/1000000)), ((200417/1000000),(83601/200000)), ((170073/250000),(406289/500000)), ((14759/15625),1), ((115417/500000),(170223/500000)), ((18483/62500),(504779/1000000)), ((472973/500000),1)]
def cutGroup10 : List Cut := [⟨33,3,true,(572887/1000000)⟩, ⟨1,1,true,(3751/25000)⟩, ⟨1,5,true,(616501/1000000)⟩, ⟨34,11,true,(115417/500000)⟩, ⟨2,0,false,(88369/250000)⟩, ⟨2,2,true,(743151/1000000)⟩, ⟨2,12,true,(18483/62500)⟩, ⟨2,13,true,(472973/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((41239/200000),(351231/1000000)), ((3751/25000),(11333/50000)), ((743151/1000000),(791709/1000000)), ((296457/500000),(677323/1000000)), ((647199/1000000),(797453/1000000)), ((680991/1000000),(826027/1000000)), ((95943/200000),(552323/1000000)), ((41243/250000),(221543/1000000)), ((200417/1000000),(83601/200000)), ((170073/250000),(406289/500000)), ((967991/1000000),1), ((115417/500000),(315243/1000000)), ((18483/62500),(222991/500000)), ((472973/500000),1)]
def cutGroup11 : List Cut := [⟨3,0,false,(351231/1000000)⟩, ⟨3,5,true,(680991/1000000)⟩, ⟨4,4,true,(647199/1000000)⟩, ⟨4,12,false,(222991/500000)⟩, ⟨10,2,false,(791709/1000000)⟩, ⟨10,3,true,(296457/500000)⟩, ⟨10,10,true,(967991/1000000)⟩, ⟨10,11,false,(315243/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((41239/200000),(351231/1000000)), ((3751/25000),(11333/50000)), ((765749/1000000),(791709/1000000)), ((296457/500000),(653041/1000000)), ((647199/1000000),(797453/1000000)), ((716711/1000000),(383393/500000)), ((95943/200000),(50009/100000)), ((41243/250000),(92353/500000)), ((23337/100000),(83601/200000)), ((170073/250000),(406289/500000)), ((967991/1000000),1), ((115417/500000),(315243/1000000)), ((18483/62500),(222991/500000)), ((238117/250000),1)]
def cutGroup12 : List Cut := [⟨11,3,false,(653041/1000000)⟩, ⟨36,5,false,(383393/500000)⟩, ⟨36,13,true,(238117/250000)⟩, ⟨15,2,true,(765749/1000000)⟩, ⟨15,5,true,(716711/1000000)⟩, ⟨15,6,false,(50009/100000)⟩, ⟨15,7,false,(92353/500000)⟩, ⟨39,8,true,(23337/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨39,9,false,(25083/31250)⟩, ⟨17,9,false,(193429/250000)⟩, ⟨40,8,false,(82039/200000)⟩, ⟨19,8,false,(14213/40000)⟩, ⟨20,3,false,(61541/100000)⟩, ⟨20,5,false,(72911/100000)⟩, ⟨20,8,true,(145379/500000)⟩, ⟨20,9,true,(382861/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor21.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor21 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact coordinate_false p hbox hs hstate31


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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmppm
