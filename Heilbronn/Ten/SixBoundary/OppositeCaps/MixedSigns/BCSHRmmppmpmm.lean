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

/-! The scalar contradiction of the BC/SH route Rmmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmpmm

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 6, .central true, .hull 2, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 5, .central true, .hull 2, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht12 (by rfl)
  let tb21 := (Bracket.fact (7,8,1) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht20 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33307065099/62500000000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (69416594339/200000000000)⟩, ⟨249, true, (3575745684747/11000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (140908261143/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨34, true, (286109183719/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (426847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((426847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (218787/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((218787/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (317921244821/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((317921244821/500000000000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (140908261143/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-140908261143/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (0,3,4) true (286109183719/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-286109183719/1000000000000))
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
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(-1,[249, 579]), (1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 5 0 1 7 9
def clause : Clause := [[(-1,[17, 459]), (-1,[179, 45]), (-1,[79, 145]), (1,[19, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(-1,[27, 179]), (1,[17, 279]), (-1,[79, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.quad (0,2,3,8) [6] true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.quad (2,3,8,4) [6] false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,2,4,7,9⟩
def clause : Clause := [[(-1,[245, 579]), (-1,[257, 459]), (1,[259, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(-1,[39, 579]), (1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(1,[57, 149]), (-1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [[(-1,[25, 179]), (-1,[125, 79]), (1,[15, 279]), (-1,[12, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,0,2,1,7⟩
def clause : Clause := [[(-1,[29, 179]), (1,[19, 279]), (-1,[79, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,2,3,5,7⟩
def clause : Clause := [[(-1,[239, 579]), (1,[259, 379]), (-1,[279, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 9 0 4 5 1
def clause : Clause := [[(-1,[45, 179]), (-1,[145, 79]), (1,[15, 479]), (-1,[14, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause]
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
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    signed_clause hs C27.terms (by
      have h := p.upper_area.1
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,2,3,8) [6] true (by decide +kernel),
    quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    signed_clause hs C68.terms (by
      have h := p.upper_area.2
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 38, 16], ⟨17, false, (48543/200000)⟩⟩, ⟨.polynomial 1, [2, 22, 20], ⟨457, false, (371449/1000000)⟩⟩, ⟨.polynomial 2, [2, 23, 18], ⟨479, false, (169101/500000)⟩⟩, ⟨.polynomial 3, [50, 31, 47, 33, 18], ⟨358, true, (62923/500000)⟩⟩, ⟨.polynomial 4, [52, 29, 49, 33, 17], ⟨346, true, (26643/250000)⟩⟩, ⟨.polynomial 5, [48, 22, 46, 27, 3], ⟨59, true, (93843/1000000)⟩⟩, ⟨.polynomial 6, [36, 24, 32, 28, 7], ⟨359, true, (22663/200000)⟩⟩, ⟨.polynomial 7, [53, 27, 47, 36, 9], ⟨14, true, (291757/1000000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (291757/1000000)⟩, ⟨359, true, (22663/200000)⟩, ⟨59, true, (93843/1000000)⟩, ⟨346, true, (26643/250000)⟩, ⟨358, true, (62923/500000)⟩, ⟨479, false, (169101/500000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨17, false, (48543/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 24, 48, 29, 8], ⟨17, true, (101259/1000000)⟩⟩, ⟨.polynomial 9, [44, 28, 41, 30, 10], ⟨127, true, (8667/62500)⟩⟩, ⟨.polynomial 10, [39, 29, 36, 31, 11], ⟨137, true, (81369/500000)⟩⟩, ⟨.polynomial 11, [44, 28, 42, 33, 8], ⟨259, true, (114961/1000000)⟩⟩, ⟨.polynomial 12, [58, 46, 37, 64, 57, 47, 20], ⟨16, true, (155121/1000000)⟩⟩, ⟨.polynomial 13, [65, 38, 47, 59, 62, 42, 19], ⟨46, true, (64813/500000)⟩⟩, ⟨.polynomial 14, [31, 60, 52, 40, 8, 3, 16], ⟨57, true, (32891/250000)⟩⟩, ⟨.polynomial 15, [6, 37, 31, 58, 53, 39, 24], ⟨457, true, (71811/500000)⟩⟩]
def state1 : List Endpoint := [⟨457, true, (71811/500000)⟩, ⟨57, true, (32891/250000)⟩, ⟨46, true, (64813/500000)⟩, ⟨16, true, (155121/1000000)⟩, ⟨259, true, (114961/1000000)⟩, ⟨137, true, (81369/500000)⟩, ⟨127, true, (8667/62500)⟩, ⟨17, true, (101259/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [33, 51, 47, 40, 4, 37, 16], ⟨257, true, (19473/125000)⟩⟩, ⟨.polynomial 17, [64, 37, 59, 44, 63, 39, 20], ⟨49, true, (139899/500000)⟩⟩, ⟨.polynomial 18, [65, 34, 44, 56, 64, 35, 29], ⟨379, true, (49173/250000)⟩⟩, ⟨.polynomial 19, [49, 35, 43, 0, 48, 36, 22], ⟨479, true, (128431/1000000)⟩⟩, ⟨.polynomial 20, [65, 6, 15], ⟨34, true, (164599/500000)⟩⟩, ⟨.polynomial 21, [66, 8, 46], ⟨13, true, (341121/1000000)⟩⟩, ⟨.polynomial 22, [13, 60, 38], ⟨19, true, (287259/1000000)⟩⟩, ⟨.polynomial 23, [6, 13, 42], ⟨125, true, (6054/15625)⟩⟩]
def state2 : List Endpoint := [⟨125, true, (6054/15625)⟩, ⟨19, true, (287259/1000000)⟩, ⟨13, true, (341121/1000000)⟩, ⟨34, true, (164599/500000)⟩, ⟨479, true, (128431/1000000)⟩, ⟨379, true, (49173/250000)⟩, ⟨49, true, (139899/500000)⟩, ⟨257, true, (19473/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 5, 40], ⟨139, true, (45243/100000)⟩⟩, ⟨.polynomial 25, [9, 46, 44], ⟨145, true, (164811/500000)⟩⟩, ⟨.polynomial 26, [47, 6, 42], ⟨149, true, (314431/1000000)⟩⟩, ⟨.polynomial 27, [1], ⟨134, false, (335189/500000)⟩⟩, ⟨.polynomial 28, [], ⟨238, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [42, 54, 16, 74, 8, 58], ⟨346, true, (56437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [43, 55, 17, 75, 73, 60, 4], ⟨456, true, (24117/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [40, 47, 69, 22, 82, 7, 19], ⟨257, true, (18751/100000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (18751/100000)⟩, ⟨456, true, (24117/125000)⟩, ⟨346, true, (56437/500000)⟩, ⟨238, false, (249/1000)⟩, ⟨134, false, (335189/500000)⟩, ⟨149, true, (314431/1000000)⟩, ⟨145, true, (164811/500000)⟩, ⟨139, true, (45243/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [41, 48, 70, 23, 79, 58, 25], ⟨357, true, (295361/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [42, 49, 71, 24, 11, 35], ⟨137, false, (316641/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [43, 50, 72, 25, 77, 8, 56], ⟨457, true, (185289/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [44, 51, 73, 26, 17, 8], ⟨479, true, (16113/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 6, 70, 73, 86, 14, 28], ⟨16, true, (167711/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [39, 53, 18, 26, 15, 14], ⟨17, true, (113727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [39, 57, 59, 3, 90, 89, 88], ⟨27, true, (118961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 58, 60, 4, 18, 86, 17], ⟨37, true, (91787/250000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (91787/250000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨17, true, (113727/1000000)⟩, ⟨16, true, (167711/1000000)⟩, ⟨479, true, (16113/125000)⟩, ⟨457, true, (185289/1000000)⟩, ⟨137, false, (316641/1000000)⟩, ⟨357, true, (295361/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [41, 59, 61, 5, 75, 16], ⟨127, true, (2272/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [42, 60, 62, 6, 68, 34, 43], ⟨379, false, (402461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [43, 61, 63, 7, 64, 42], ⟨479, false, (16689/50000)⟩⟩, ⟨.polynomial 29, [88, 29, 13], ⟨34, true, (671/2000)⟩⟩, ⟨.polynomial 30, [89, 7, 69], ⟨13, true, (353711/1000000)⟩⟩, ⟨.polynomial 31, [30, 7, 64], ⟨15, true, (338291/1000000)⟩⟩, ⟨.polynomial 32, [83, 80, 16], ⟨234, true, (149437/500000)⟩⟩, ⟨.polynomial 33, [15, 6, 66], ⟨125, true, (212959/500000)⟩⟩]
def state5 : List Endpoint := [⟨125, true, (212959/500000)⟩, ⟨234, true, (149437/500000)⟩, ⟨15, true, (338291/1000000)⟩, ⟨13, true, (353711/1000000)⟩, ⟨34, true, (671/2000)⟩, ⟨479, false, (16689/50000)⟩, ⟨379, false, (402461/1000000)⟩, ⟨127, true, (2272/15625)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨125, true, (212959/500000)⟩, ⟨234, true, (149437/500000)⟩, ⟨15, true, (338291/1000000)⟩, ⟨13, true, (353711/1000000)⟩, ⟨34, true, (671/2000)⟩, ⟨479, false, (16689/50000)⟩, ⟨379, false, (402461/1000000)⟩, ⟨37, true, (91787/250000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨16, true, (167711/1000000)⟩, ⟨479, true, (16113/125000)⟩, ⟨457, true, (185289/1000000)⟩, ⟨137, false, (316641/1000000)⟩, ⟨357, true, (295361/1000000)⟩, ⟨257, true, (18751/100000)⟩, ⟨456, true, (24117/125000)⟩, ⟨238, false, (249/1000)⟩, ⟨134, false, (335189/500000)⟩, ⟨139, true, (45243/100000)⟩, ⟨137, true, (81369/500000)⟩, ⟨358, true, (62923/500000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨17, false, (48543/200000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨34, false, (359091738857/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨249, true, (3575745684747/11000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 37, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 92, 93, 95, 97, 98, 99, 100, 101] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [13, 19, 42], ⟨135, true, (551099/1000000)⟩⟩, ⟨.polynomial 1, [12, 44, 43], ⟨145, true, (371289/1000000)⟩⟩, ⟨.polynomial 2, [45, 12, 41], ⟨149, true, (39363/125000)⟩⟩, ⟨.polynomial 4, [7, 49, 62, 52, 39], ⟨346, true, (28449/250000)⟩⟩, ⟨.polynomial 35, [7, 24, 62, 3, 41], ⟨138, true, (232249/1000000)⟩⟩, ⟨.polynomial 36, [55, 0, 53, 4, 22], ⟨358, true, (127139/1000000)⟩⟩, ⟨.polynomial 37, [7, 4, 59, 56, 23], ⟨245, true, (27119/100000)⟩⟩, ⟨.polynomial 9, [60, 49, 7, 50, 31], ⟨127, true, (6073/40000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (6073/40000)⟩, ⟨245, true, (27119/100000)⟩, ⟨358, true, (127139/1000000)⟩, ⟨138, true, (232249/1000000)⟩, ⟨346, true, (28449/250000)⟩, ⟨149, true, (39363/125000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨135, true, (551099/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 10, [57, 50, 7, 51, 32], ⟨137, true, (41443/250000)⟩⟩, ⟨.polynomial 38, [17, 48, 65, 1, 31], ⟨279, true, (20751/200000)⟩⟩, ⟨.polynomial 39, [17, 50, 66, 23, 16], ⟨57, true, (153091/1000000)⟩⟩, ⟨.polynomial 40, [18, 50, 67, 2, 17], ⟨17, true, (61573/500000)⟩⟩, ⟨.polynomial 11, [63, 52, 2, 56, 17], ⟨259, true, (119481/1000000)⟩⟩, ⟨.polynomial 41, [60, 54, 31, 57, 36], ⟨359, true, (12111/100000)⟩⟩, ⟨.polynomial 42, [7, 73, 29, 79, 66, 74, 52], ⟨256, true, (12911/100000)⟩⟩, ⟨.polynomial 43, [14, 76, 17, 70, 18, 0, 52], ⟨126, true, (75191/500000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (75191/500000)⟩, ⟨256, true, (12911/100000)⟩, ⟨359, true, (12111/100000)⟩, ⟨259, true, (119481/1000000)⟩, ⟨17, true, (61573/500000)⟩, ⟨57, true, (153091/1000000)⟩, ⟨279, true, (20751/200000)⟩, ⟨137, true, (41443/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [66, 0, 14, 71, 15, 68, 33], ⟨256, true, (8039/50000)⟩⟩, ⟨.polynomial 13, [81, 63, 69, 20, 78, 66, 46], ⟨46, true, (70277/500000)⟩⟩, ⟨.polynomial 17, [78, 15, 20, 65, 21, 62, 44], ⟨49, true, (326339/1000000)⟩⟩, ⟨.polynomial 45, [23, 61, 69, 7, 79, 62, 31], ⟨45, true, (155981/500000)⟩⟩, ⟨.polynomial 18, [80, 59, 19, 76, 23, 60, 54], ⟨379, true, (210279/1000000)⟩⟩, ⟨.polynomial 19, [71, 60, 19, 0, 70, 61, 47], ⟨479, true, (155603/1000000)⟩⟩, ⟨.polynomial 20, [81, 4, 18], ⟨34, true, (6947/20000)⟩⟩, ⟨.polynomial 46, [12, 11, 65], ⟨15, true, (369237/1000000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (369237/1000000)⟩, ⟨34, true, (6947/20000)⟩, ⟨479, true, (155603/1000000)⟩, ⟨379, true, (210279/1000000)⟩, ⟨45, true, (155981/500000)⟩, ⟨49, true, (326339/1000000)⟩, ⟨46, true, (70277/500000)⟩, ⟨256, true, (8039/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [12, 80, 63], ⟨19, true, (154573/500000)⟩⟩, ⟨.polynomial 23, [39, 17, 67], ⟨125, true, (86467/200000)⟩⟩, ⟨.polynomial 47, [39, 17, 68], ⟨135, true, (554133/1000000)⟩⟩, ⟨.polynomial 26, [70, 5, 66], ⟨149, true, (341603/1000000)⟩⟩, ⟨.polynomial 48, [44], ⟨28, true, (1/5)⟩⟩, ⟨.polynomial 49, [45], ⟨248, true, (1/5)⟩⟩, ⟨.polynomial 50, [6], ⟨13, true, (369237/1000000)⟩⟩, ⟨.polynomial 27, [29], ⟨134, false, (628711/1000000)⟩⟩]
def state9 : List Endpoint := [⟨134, false, (628711/1000000)⟩, ⟨13, true, (369237/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨149, true, (341603/1000000)⟩, ⟨135, true, (554133/1000000)⟩, ⟨125, true, (86467/200000)⟩, ⟨19, true, (154573/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨134, false, (628711/1000000)⟩, ⟨13, true, (369237/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨149, true, (341603/1000000)⟩, ⟨135, true, (554133/1000000)⟩, ⟨125, true, (86467/200000)⟩, ⟨19, true, (154573/500000)⟩, ⟨15, true, (369237/1000000)⟩, ⟨34, true, (6947/20000)⟩, ⟨379, true, (210279/1000000)⟩, ⟨45, true, (155981/500000)⟩, ⟨49, true, (326339/1000000)⟩, ⟨46, true, (70277/500000)⟩, ⟨256, true, (8039/50000)⟩, ⟨359, true, (12111/100000)⟩, ⟨259, true, (119481/1000000)⟩, ⟨17, true, (61573/500000)⟩, ⟨57, true, (153091/1000000)⟩, ⟨137, true, (41443/250000)⟩, ⟨358, true, (127139/1000000)⟩, ⟨145, true, (371289/1000000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨16, true, (167711/1000000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 26, 30, 40, 41, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [38, 47, 23, 59, 9, 50], ⟨346, true, (115529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [39, 48, 24, 60, 61, 6], ⟨356, true, (15899/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [36, 42, 58, 19, 65, 8, 18], ⟨257, true, (49951/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [37, 43, 59, 20, 63, 8, 18], ⟨357, true, (304377/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [38, 44, 60, 21, 5, 31], ⟨137, false, (155271/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [39, 45, 61, 22, 16, 26, 50], ⟨457, true, (200867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [38, 4, 20, 61, 68, 7, 14], ⟨16, true, (2956/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [34, 47, 17, 26, 8, 14], ⟨17, true, (62019/500000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (62019/500000)⟩, ⟨16, true, (2956/15625)⟩, ⟨457, true, (200867/1000000)⟩, ⟨137, false, (155271/500000)⟩, ⟨357, true, (304377/1000000)⟩, ⟨257, true, (49951/250000)⟩, ⟨356, true, (15899/100000)⟩, ⟨346, true, (115529/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 51, 52, 2, 17, 68, 9], ⟨37, true, (77239/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [35, 52, 53, 3, 62, 15], ⟨127, true, (30579/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [36, 53, 54, 4, 60, 15], ⟨137, true, (83139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [37, 54, 55, 5, 59, 26, 38], ⟨379, false, (10029/25000)⟩⟩, ⟨.polynomial 29, [71, 25, 11], ⟨34, true, (349083/1000000)⟩⟩, ⟨.polynomial 30, [72, 6, 60], ⟨13, true, (23449/62500)⟩⟩, ⟨.polynomial 31, [32, 6, 57], ⟨15, true, (370129/1000000)⟩⟩, ⟨.polynomial 0, [7, 71, 55], ⟨19, true, (155019/500000)⟩⟩]
def state11 : List Endpoint := [⟨19, true, (155019/500000)⟩, ⟨15, true, (370129/1000000)⟩, ⟨13, true, (23449/62500)⟩, ⟨34, true, (349083/1000000)⟩, ⟨379, false, (10029/25000)⟩, ⟨137, true, (83139/500000)⟩, ⟨127, true, (30579/200000)⟩, ⟨37, true, (77239/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [71, 68, 15], ⟨234, true, (301529/1000000)⟩⟩, ⟨.polynomial 33, [14, 7, 60], ⟨125, true, (445699/1000000)⟩⟩, ⟨.polynomial 34, [14, 7, 61], ⟨135, true, (112731/200000)⟩⟩, ⟨.polynomial 51, [8, 29, 59], ⟨139, true, (469557/1000000)⟩⟩, ⟨.polynomial 1, [14, 64, 63], ⟨145, true, (386867/1000000)⟩⟩, ⟨.polynomial 4, [8, 68, 80, 71, 59], ⟨346, true, (115783/1000000)⟩⟩, ⟨.polynomial 35, [8, 42, 80, 3, 61], ⟨138, true, (120043/500000)⟩⟩, ⟨.polynomial 36, [74, 0, 72, 4, 23], ⟨358, true, (69623/500000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (69623/500000)⟩, ⟨138, true, (120043/500000)⟩, ⟨346, true, (115783/1000000)⟩, ⟨145, true, (386867/1000000)⟩, ⟨139, true, (469557/1000000)⟩, ⟨135, true, (112731/200000)⟩, ⟨125, true, (445699/1000000)⟩, ⟨234, true, (301529/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [7, 3, 77, 75, 24], ⟨245, true, (149101/500000)⟩⟩, ⟨.polynomial 52, [78, 71, 27, 4, 55], ⟨148, true, (177387/1000000)⟩⟩, ⟨.polynomial 53, [1, 67, 23, 71, 50], ⟨259, true, (62343/500000)⟩⟩, ⟨.polynomial 7, [13, 31, 11, 77, 54], ⟨14, true, (96149/250000)⟩⟩, ⟨.polynomial 9, [81, 71, 10, 72, 54], ⟨127, true, (1241/8000)⟩⟩, ⟨.polynomial 10, [79, 72, 10, 73, 55], ⟨137, true, (167867/1000000)⟩⟩, ⟨.polynomial 39, [21, 71, 86, 26, 18], ⟨57, true, (160093/1000000)⟩⟩, ⟨.polynomial 40, [22, 71, 87, 1, 19], ⟨17, true, (64223/500000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (64223/500000)⟩, ⟨57, true, (160093/1000000)⟩, ⟨137, true, (167867/1000000)⟩, ⟨127, true, (1241/8000)⟩, ⟨14, true, (96149/250000)⟩, ⟨259, true, (62343/500000)⟩, ⟨148, true, (177387/1000000)⟩, ⟨245, true, (149101/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [80, 74, 12, 77, 57], ⟨359, true, (31037/250000)⟩⟩, ⟨.polynomial 54, [37, 92, 13, 46, 81, 26, 33], ⟨69, true, (112389/500000)⟩⟩, ⟨.polynomial 55, [84, 90, 38, 25, 82, 2, 61], ⟨47, true, (2937/10000)⟩⟩, ⟨.polynomial 43, [16, 96, 20, 90, 21, 49, 74], ⟨126, true, (5387/31250)⟩⟩, ⟨.polynomial 44, [87, 0, 15, 91, 17, 88, 36], ⟨256, true, (180717/1000000)⟩⟩, ⟨.polynomial 13, [101, 84, 89, 23, 98, 87, 68], ⟨46, true, (71847/500000)⟩⟩, ⟨.polynomial 56, [42, 97, 22, 16, 50, 85, 75], ⟨369, true, (131593/1000000)⟩⟩, ⟨.polynomial 57, [99, 13, 15, 11, 97, 18, 39], ⟨58, true, (407217/1000000)⟩⟩]
def state14 : List Endpoint := [⟨58, true, (407217/1000000)⟩, ⟨369, true, (131593/1000000)⟩, ⟨46, true, (71847/500000)⟩, ⟨256, true, (180717/1000000)⟩, ⟨126, true, (5387/31250)⟩, ⟨47, true, (2937/10000)⟩, ⟨69, true, (112389/500000)⟩, ⟨359, true, (31037/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨58, true, (407217/1000000)⟩, ⟨369, true, (131593/1000000)⟩, ⟨46, true, (71847/500000)⟩, ⟨256, true, (180717/1000000)⟩, ⟨47, true, (2937/10000)⟩, ⟨69, true, (112389/500000)⟩, ⟨359, true, (31037/250000)⟩, ⟨17, true, (64223/500000)⟩, ⟨57, true, (160093/1000000)⟩, ⟨137, true, (167867/1000000)⟩, ⟨127, true, (1241/8000)⟩, ⟨14, true, (96149/250000)⟩, ⟨259, true, (62343/500000)⟩, ⟨148, true, (177387/1000000)⟩, ⟨358, true, (69623/500000)⟩, ⟨346, true, (115783/1000000)⟩, ⟨145, true, (386867/1000000)⟩, ⟨135, true, (112731/200000)⟩, ⟨15, true, (370129/1000000)⟩, ⟨13, true, (23449/62500)⟩, ⟨34, true, (349083/1000000)⟩, ⟨37, true, (77239/200000)⟩, ⟨16, true, (2956/15625)⟩, ⟨137, false, (155271/500000)⟩, ⟨357, true, (304377/1000000)⟩, ⟨257, true, (49951/250000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨149, true, (341603/1000000)⟩, ⟨27, true, (118961/1000000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 25, 26, 27, 31, 33, 35, 36, 37, 42, 43, 44, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 17, [66, 28, 18, 54, 19, 51, 34], ⟨49, true, (353931/1000000)⟩⟩, ⟨.polynomial 45, [21, 50, 58, 8, 67, 51, 24], ⟨45, true, (324653/1000000)⟩⟩, ⟨.polynomial 18, [68, 48, 19, 64, 21, 49, 44], ⟨379, true, (26907/125000)⟩⟩, ⟨.polynomial 19, [60, 49, 19, 0, 59, 50, 37], ⟨479, true, (5053/31250)⟩⟩, ⟨.polynomial 20, [69, 6, 19], ⟨34, true, (352477/1000000)⟩⟩, ⟨.polynomial 58, [70, 10, 6], ⟨39, true, (449371/1000000)⟩⟩, ⟨.polynomial 46, [14, 13, 55], ⟨15, true, (381539/1000000)⟩⟩, ⟨.polynomial 22, [14, 69, 53], ⟨19, true, (157223/500000)⟩⟩]
def state15 : List Endpoint := [⟨19, true, (157223/500000)⟩, ⟨15, true, (381539/1000000)⟩, ⟨39, true, (449371/1000000)⟩, ⟨34, true, (352477/1000000)⟩, ⟨479, true, (5053/31250)⟩, ⟨379, true, (26907/125000)⟩, ⟨45, true, (324653/1000000)⟩, ⟨49, true, (353931/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [33, 18, 57], ⟨125, true, (447929/1000000)⟩⟩, ⟨.polynomial 47, [33, 18, 58], ⟨135, true, (141311/250000)⟩⟩, ⟨.polynomial 24, [19, 7, 56], ⟨139, true, (476123/1000000)⟩⟩, ⟨.polynomial 26, [61, 7, 57], ⟨149, true, (21731/62500)⟩⟩, ⟨.polynomial 50, [5], ⟨13, true, (381539/1000000)⟩⟩, ⟨.polynomial 27, [29], ⟨134, false, (613133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [58, 67, 36, 79, 9, 70], ⟨346, true, (116279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [59, 68, 37, 80, 81, 5], ⟨356, true, (32123/200000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (32123/200000)⟩, ⟨346, true, (116279/1000000)⟩, ⟨134, false, (613133/1000000)⟩, ⟨13, true, (381539/1000000)⟩, ⟨149, true, (21731/62500)⟩, ⟨139, true, (476123/1000000)⟩, ⟨135, true, (141311/250000)⟩, ⟨125, true, (447929/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [60, 69, 38, 81, 10, 5], ⟨369, true, (135361/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [57, 63, 79, 24, 86, 8, 29], ⟨257, true, (103067/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [58, 64, 80, 25, 84, 8, 24], ⟨357, true, (308507/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [59, 65, 81, 26, 6, 52], ⟨137, false, (153937/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [60, 66, 82, 27, 18, 36, 71], ⟨457, true, (206999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [60, 6, 79, 82, 50, 42, 25], ⟨67, true, (48213/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [60, 6, 25, 83, 90, 9, 15], ⟨16, true, (2517/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 72, 73, 2, 82, 14], ⟨127, true, (155497/1000000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (155497/1000000)⟩, ⟨16, true, (2517/12500)⟩, ⟨67, true, (48213/250000)⟩, ⟨457, true, (206999/1000000)⟩, ⟨137, false, (153937/500000)⟩, ⟨357, true, (308507/1000000)⟩, ⟨257, true, (103067/500000)⟩, ⟨369, true, (135361/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [56, 73, 74, 3, 80, 14], ⟨137, true, (42033/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [57, 74, 75, 4, 10, 9, 78], ⟨367, true, (108163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [58, 75, 76, 5, 80, 32, 59], ⟨379, false, (400653/1000000)⟩⟩, ⟨.polynomial 29, [92, 29, 12], ⟨34, true, (352973/1000000)⟩⟩, ⟨.polynomial 30, [93, 5, 81], ⟨13, true, (2421/6250)⟩⟩, ⟨.polynomial 59, [94, 7, 3], ⟨37, true, (78803/200000)⟩⟩, ⟨.polynomial 60, [95, 35, 13], ⟨39, true, (453139/1000000)⟩⟩, ⟨.polynomial 32, [92, 89, 16], ⟨234, true, (302279/1000000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (302279/1000000)⟩, ⟨39, true, (453139/1000000)⟩, ⟨37, true, (78803/200000)⟩, ⟨13, true, (2421/6250)⟩, ⟨34, true, (352973/1000000)⟩, ⟨379, false, (400653/1000000)⟩, ⟨367, true, (108163/1000000)⟩, ⟨137, true, (42033/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨234, true, (302279/1000000)⟩, ⟨39, true, (453139/1000000)⟩, ⟨37, true, (78803/200000)⟩, ⟨13, true, (2421/6250)⟩, ⟨34, true, (352973/1000000)⟩, ⟨379, false, (400653/1000000)⟩, ⟨137, true, (42033/250000)⟩, ⟨127, true, (155497/1000000)⟩, ⟨16, true, (2517/12500)⟩, ⟨457, true, (206999/1000000)⟩, ⟨137, false, (153937/500000)⟩, ⟨357, true, (308507/1000000)⟩, ⟨257, true, (103067/500000)⟩, ⟨134, false, (613133/1000000)⟩, ⟨149, true, (21731/62500)⟩, ⟨19, true, (157223/500000)⟩, ⟨15, true, (381539/1000000)⟩, ⟨379, true, (26907/125000)⟩, ⟨49, true, (353931/1000000)⟩, ⟨58, true, (407217/1000000)⟩, ⟨46, true, (71847/500000)⟩, ⟨256, true, (180717/1000000)⟩, ⟨359, true, (31037/250000)⟩, ⟨14, true, (96149/250000)⟩, ⟨148, true, (177387/1000000)⟩, ⟨358, true, (69623/500000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨457, false, (371449/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨14, false, (186209/250000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 18, 20, 24, 25, 29, 31, 32, 34, 35, 38, 43, 45, 46, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [12, 7, 48], ⟨125, true, (454631/1000000)⟩⟩, ⟨.polynomial 34, [12, 7, 49], ⟨135, true, (569639/1000000)⟩⟩, ⟨.polynomial 51, [8, 19, 47], ⟨139, true, (119097/250000)⟩⟩, ⟨.polynomial 1, [12, 52, 51], ⟨145, true, (392999/1000000)⟩⟩, ⟨.polynomial 61, [7, 23, 67, 20, 48], ⟨18, true, (61893/200000)⟩⟩, ⟨.polynomial 4, [9, 57, 69, 60, 48], ⟨346, true, (116351/1000000)⟩⟩, ⟨.polynomial 35, [9, 31, 69, 4, 50], ⟨138, true, (62337/250000)⟩⟩, ⟨.polynomial 36, [63, 0, 61, 5, 20], ⟨358, true, (72951/500000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (72951/500000)⟩, ⟨138, true, (62337/250000)⟩, ⟨346, true, (116351/1000000)⟩, ⟨18, true, (61893/200000)⟩, ⟨145, true, (392999/1000000)⟩, ⟨139, true, (119097/250000)⟩, ⟨135, true, (569639/1000000)⟩, ⟨125, true, (454631/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [12, 32, 31, 62, 21], ⟨48, true, (80227/500000)⟩⟩, ⟨.polynomial 37, [9, 5, 67, 65, 22], ⟨245, true, (12371/40000)⟩⟩, ⟨.polynomial 52, [68, 61, 36, 6, 45], ⟨148, true, (35833/200000)⟩⟩, ⟨.polynomial 53, [1, 57, 23, 61, 40], ⟨259, true, (129043/1000000)⟩⟩, ⟨.polynomial 7, [15, 26, 27, 67, 44], ⟨14, true, (49609/125000)⟩⟩, ⟨.polynomial 9, [71, 61, 12, 62, 44], ⟨127, true, (31323/200000)⟩⟩, ⟨.polynomial 10, [69, 62, 12, 63, 45], ⟨137, true, (33773/200000)⟩⟩, ⟨.polynomial 40, [17, 60, 76, 0, 20], ⟨17, true, (4083/31250)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (4083/31250)⟩, ⟨137, true, (33773/200000)⟩, ⟨127, true, (31323/200000)⟩, ⟨14, true, (49609/125000)⟩, ⟨259, true, (129043/1000000)⟩, ⟨148, true, (35833/200000)⟩, ⟨245, true, (12371/40000)⟩, ⟨48, true, (80227/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [17, 62, 77, 38, 21], ⟨59, true, (67/500)⟩⟩, ⟨.polynomial 41, [70, 64, 14, 67, 47], ⟨359, true, (1567/12500)⟩⟩, ⟨.polynomial 54, [32, 82, 15, 38, 71, 26, 31], ⟨69, true, (23999/100000)⟩⟩, ⟨.polynomial 64, [33, 82, 16, 10, 72, 14, 32], ⟨89, true, (9977/25000)⟩⟩, ⟨.polynomial 43, [18, 86, 36, 80, 23, 41, 64], ⟨126, true, (185619/1000000)⟩⟩, ⟨.polynomial 44, [77, 0, 17, 81, 19, 78, 34], ⟨256, true, (38061/200000)⟩⟩, ⟨.polynomial 65, [36, 82, 19, 79, 75, 1, 35], ⟨269, true, (48673/250000)⟩⟩, ⟨.polynomial 13, [92, 75, 80, 26, 89, 78, 59], ⟨46, true, (5819/40000)⟩⟩]
def state21 : List Endpoint := [⟨46, true, (5819/40000)⟩, ⟨269, true, (48673/250000)⟩, ⟨256, true, (38061/200000)⟩, ⟨126, true, (185619/1000000)⟩, ⟨89, true, (9977/25000)⟩, ⟨69, true, (23999/100000)⟩, ⟨359, true, (1567/12500)⟩, ⟨59, true, (67/500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [38, 88, 39, 18, 42, 76, 66], ⟨369, true, (34181/250000)⟩⟩, ⟨.polynomial 57, [90, 14, 17, 12, 88, 21, 38], ⟨58, true, (107249/250000)⟩⟩, ⟨.polynomial 66, [72, 13, 87, 22, 9, 75, 56], ⟨57, true, (81953/500000)⟩⟩, ⟨.polynomial 45, [31, 75, 83, 11, 92, 76, 37], ⟨45, true, (82423/250000)⟩⟩, ⟨.polynomial 67, [96, 73, 27, 89, 95, 74, 69], ⟨279, true, (105969/1000000)⟩⟩, ⟨.polynomial 18, [94, 74, 27, 90, 32, 75, 70], ⟨379, true, (27239/125000)⟩⟩, ⟨.polynomial 19, [86, 75, 26, 0, 85, 76, 63], ⟨479, true, (32893/200000)⟩⟩, ⟨.polynomial 20, [95, 7, 25], ⟨34, true, (177413/500000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (177413/500000)⟩, ⟨479, true, (32893/200000)⟩, ⟨379, true, (27239/125000)⟩, ⟨279, true, (105969/1000000)⟩, ⟨45, true, (82423/250000)⟩, ⟨57, true, (81953/500000)⟩, ⟨58, true, (107249/250000)⟩, ⟨369, true, (34181/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨34, true, (177413/500000)⟩, ⟨479, true, (32893/200000)⟩, ⟨379, true, (27239/125000)⟩, ⟨279, true, (105969/1000000)⟩, ⟨45, true, (82423/250000)⟩, ⟨57, true, (81953/500000)⟩, ⟨58, true, (107249/250000)⟩, ⟨369, true, (34181/250000)⟩, ⟨46, true, (5819/40000)⟩, ⟨269, true, (48673/250000)⟩, ⟨256, true, (38061/200000)⟩, ⟨89, true, (9977/25000)⟩, ⟨69, true, (23999/100000)⟩, ⟨359, true, (1567/12500)⟩, ⟨17, true, (4083/31250)⟩, ⟨137, true, (33773/200000)⟩, ⟨127, true, (31323/200000)⟩, ⟨14, true, (49609/125000)⟩, ⟨259, true, (129043/1000000)⟩, ⟨148, true, (35833/200000)⟩, ⟨358, true, (72951/500000)⟩, ⟨145, true, (392999/1000000)⟩, ⟨16, true, (2517/12500)⟩, ⟨357, true, (308507/1000000)⟩, ⟨257, true, (103067/500000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 28, 40, 43, 44, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 58, [60, 12, 7], ⟨39, true, (234857/500000)⟩⟩, ⟨.polynomial 46, [6, 15, 45], ⟨15, true, (193781/500000)⟩⟩, ⟨.polynomial 23, [26, 18, 46], ⟨125, true, (455749/1000000)⟩⟩, ⟨.polynomial 47, [26, 18, 47], ⟨135, true, (142593/250000)⟩⟩, ⟨.polynomial 24, [19, 6, 45], ⟨139, true, (479777/1000000)⟩⟩, ⟨.polynomial 26, [50, 6, 46], ⟨149, true, (70093/200000)⟩⟩, ⟨.polynomial 50, [4], ⟨13, true, (193781/500000)⟩⟩, ⟨.polynomial 27, [28], ⟨134, false, (607001/1000000)⟩⟩]
def state23 : List Endpoint := [⟨134, false, (607001/1000000)⟩, ⟨13, true, (193781/500000)⟩, ⟨149, true, (70093/200000)⟩, ⟨139, true, (479777/1000000)⟩, ⟨135, true, (142593/250000)⟩, ⟨125, true, (455749/1000000)⟩, ⟨15, true, (193781/500000)⟩, ⟨39, true, (234857/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [4], ⟨345, false, (107407/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [48, 57, 31, 69, 9, 60], ⟨346, true, (116623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [49, 58, 32, 70, 71, 6], ⟨356, true, (32273/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [50, 59, 33, 71, 10, 6], ⟨369, true, (13887/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [48, 53, 69, 26, 76, 9, 30], ⟨257, true, (210297/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [49, 54, 70, 27, 74, 9, 26], ⟨357, true, (155153/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [50, 55, 71, 28, 7, 44], ⟨137, false, (306567/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [51, 56, 72, 29, 19, 36, 61], ⟨457, true, (209423/1000000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (209423/1000000)⟩, ⟨137, false, (306567/1000000)⟩, ⟨357, true, (155153/500000)⟩, ⟨257, true, (210297/1000000)⟩, ⟨369, true, (13887/100000)⟩, ⟨356, true, (32273/200000)⟩, ⟨346, true, (116623/1000000)⟩, ⟨345, false, (107407/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [50, 5, 26, 72, 79, 9, 14], ⟨16, true, (207497/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [46, 61, 62, 1, 34, 15], ⟨17, true, (32717/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [47, 62, 63, 2, 72, 15], ⟨127, true, (156801/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [48, 63, 64, 3, 70, 15], ⟨137, true, (168987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [49, 64, 65, 4, 69, 33, 50], ⟨379, false, (400451/1000000)⟩⟩, ⟨.polynomial 29, [81, 29, 11], ⟨34, true, (177549/500000)⟩⟩, ⟨.polynomial 30, [82, 5, 70], ⟨13, true, (393497/1000000)⟩⟩, ⟨.polynomial 60, [83, 35, 11], ⟨39, true, (23593/50000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (23593/50000)⟩, ⟨13, true, (393497/1000000)⟩, ⟨34, true, (177549/500000)⟩, ⟨379, false, (400451/1000000)⟩, ⟨137, true, (168987/1000000)⟩, ⟨127, true, (156801/1000000)⟩, ⟨17, true, (32717/250000)⟩, ⟨16, true, (207497/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [29, 6, 68], ⟨15, true, (193887/500000)⟩⟩, ⟨.polynomial 0, [7, 82, 66], ⟨19, true, (79217/250000)⟩⟩, ⟨.polynomial 69, [82, 35, 14], ⟨239, true, (213281/500000)⟩⟩, ⟨.polynomial 33, [14, 8, 71], ⟨125, true, (230049/500000)⟩⟩, ⟨.polynomial 70, [9, 31, 69], ⟨129, true, (35577/100000)⟩⟩, ⟨.polynomial 34, [15, 9, 73], ⟨135, true, (572293/1000000)⟩⟩, ⟨.polynomial 51, [10, 32, 71], ⟨139, true, (479899/1000000)⟩⟩, ⟨.polynomial 1, [15, 76, 75], ⟨145, true, (395423/1000000)⟩⟩]
def state26 : List Endpoint := [⟨145, true, (395423/1000000)⟩, ⟨139, true, (479899/1000000)⟩, ⟨135, true, (572293/1000000)⟩, ⟨129, true, (35577/100000)⟩, ⟨125, true, (230049/500000)⟩, ⟨239, true, (213281/500000)⟩, ⟨19, true, (79217/250000)⟩, ⟨15, true, (193887/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [95, 43, 58, 6, 69], ⟨29, true, (2108/15625)⟩⟩, ⟨.polynomial 61, [10, 39, 92, 8, 73], ⟨18, true, (324469/1000000)⟩⟩, ⟨.polynomial 4, [12, 82, 94, 85, 73], ⟨346, true, (58331/500000)⟩⟩, ⟨.polynomial 35, [12, 55, 94, 5, 75], ⟨138, true, (50857/200000)⟩⟩, ⟨.polynomial 72, [96, 5, 12, 84, 75], ⟨369, true, (69601/500000)⟩⟩, ⟨.polynomial 36, [89, 1, 87, 7, 29], ⟨358, true, (37243/250000)⟩⟩, ⟨.polynomial 62, [16, 57, 55, 88, 30], ⟨48, true, (165617/1000000)⟩⟩, ⟨.polynomial 73, [90, 86, 89, 7, 30], ⟨148, true, (181393/1000000)⟩⟩]
def state27 : List Endpoint := [⟨148, true, (181393/1000000)⟩, ⟨48, true, (165617/1000000)⟩, ⟨358, true, (37243/250000)⟩, ⟨369, true, (69601/500000)⟩, ⟨138, true, (50857/200000)⟩, ⟨346, true, (58331/500000)⟩, ⟨18, true, (324469/1000000)⟩, ⟨29, true, (2108/15625)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨148, true, (181393/1000000)⟩, ⟨48, true, (165617/1000000)⟩, ⟨358, true, (37243/250000)⟩, ⟨369, true, (69601/500000)⟩, ⟨346, true, (58331/500000)⟩, ⟨18, true, (324469/1000000)⟩, ⟨29, true, (2108/15625)⟩, ⟨145, true, (395423/1000000)⟩, ⟨139, true, (479899/1000000)⟩, ⟨135, true, (572293/1000000)⟩, ⟨129, true, (35577/100000)⟩, ⟨125, true, (230049/500000)⟩, ⟨239, true, (213281/500000)⟩, ⟨19, true, (79217/250000)⟩, ⟨15, true, (193887/500000)⟩, ⟨39, true, (23593/50000)⟩, ⟨13, true, (393497/1000000)⟩, ⟨34, true, (177549/500000)⟩, ⟨379, false, (400451/1000000)⟩, ⟨16, true, (207497/1000000)⟩, ⟨137, false, (306567/1000000)⟩, ⟨357, true, (155153/500000)⟩, ⟨257, true, (210297/1000000)⟩, ⟨134, false, (607001/1000000)⟩, ⟨149, true, (70093/200000)⟩, ⟨46, true, (5819/40000)⟩, ⟨256, true, (38061/200000)⟩, ⟨359, true, (1567/12500)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (426847/500000)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 26, 27, 32, 34, 48, 50, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 7, [16, 24, 13, 54, 33], ⟨14, true, (403097/1000000)⟩⟩, ⟨.polynomial 74, [0, 48, 15, 49, 33], ⟨17, true, (65971/500000)⟩⟩, ⟨.polynomial 9, [59, 49, 13, 50, 34], ⟨127, true, (157527/1000000)⟩⟩, ⟨.polynomial 10, [57, 50, 12, 51, 35], ⟨137, true, (42327/250000)⟩⟩, ⟨.polynomial 75, [10, 48, 64, 14, 43], ⟨279, true, (53221/500000)⟩⟩, ⟨.polynomial 63, [20, 50, 65, 32, 23], ⟨59, true, (138697/1000000)⟩⟩, ⟨.polynomial 76, [18, 51, 1, 33, 24], ⟨259, true, (26477/200000)⟩⟩, ⟨.polynomial 41, [59, 53, 15, 56, 38], ⟨359, true, (125983/1000000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (125983/1000000)⟩, ⟨259, true, (26477/200000)⟩, ⟨59, true, (138697/1000000)⟩, ⟨279, true, (53221/500000)⟩, ⟨137, true, (42327/250000)⟩, ⟨127, true, (157527/1000000)⟩, ⟨17, true, (65971/500000)⟩, ⟨14, true, (403097/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 54, [32, 71, 16, 33, 60, 27, 31], ⟨69, true, (123703/500000)⟩⟩, ⟨.polynomial 64, [33, 71, 17, 10, 61, 14, 32], ⟨89, true, (83017/200000)⟩⟩, ⟨.polynomial 43, [19, 75, 24, 69, 26, 36, 53], ⟨126, true, (96153/500000)⟩⟩, ⟨.polynomial 44, [66, 0, 18, 70, 20, 67, 34], ⟨256, true, (194617/1000000)⟩⟩, ⟨.polynomial 65, [36, 71, 20, 68, 64, 1, 35], ⟨269, true, (200157/1000000)⟩⟩, ⟨.polynomial 13, [81, 64, 69, 29, 78, 67, 49], ⟨46, true, (146373/1000000)⟩⟩, ⟨.polynomial 57, [78, 14, 16, 13, 76, 21, 37], ⟨58, true, (87987/200000)⟩⟩, ⟨.polynomial 66, [60, 14, 75, 22, 9, 63, 46], ⟨57, true, (83137/500000)⟩⟩]
def state29 : List Endpoint := [⟨57, true, (83137/500000)⟩, ⟨58, true, (87987/200000)⟩, ⟨46, true, (146373/1000000)⟩, ⟨269, true, (200157/1000000)⟩, ⟨256, true, (194617/1000000)⟩, ⟨126, true, (96153/500000)⟩, ⟨89, true, (83017/200000)⟩, ⟨69, true, (123703/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [33, 63, 71, 14, 80, 64, 36], ⟨45, true, (83089/250000)⟩⟩, ⟨.polynomial 67, [84, 61, 28, 77, 83, 62, 58], ⟨279, true, (106769/1000000)⟩⟩, ⟨.polynomial 18, [82, 62, 27, 78, 34, 63, 59], ⟨379, true, (109599/500000)⟩⟩, ⟨.polynomial 19, [74, 63, 26, 0, 73, 64, 53], ⟨479, true, (165679/1000000)⟩⟩, ⟨.polynomial 20, [83, 6, 24], ⟨34, true, (71207/200000)⟩⟩, ⟨.polynomial 58, [84, 12, 24], ⟨39, true, (59951/125000)⟩⟩, ⟨.polynomial 46, [6, 20, 69], ⟨15, true, (24451/62500)⟩⟩, ⟨.polynomial 23, [45, 20, 70], ⟨125, true, (57603/125000)⟩⟩]
def state30 : List Endpoint := [⟨125, true, (57603/125000)⟩, ⟨15, true, (24451/62500)⟩, ⟨39, true, (59951/125000)⟩, ⟨34, true, (71207/200000)⟩, ⟨479, true, (165679/1000000)⟩, ⟨379, true, (109599/500000)⟩, ⟨279, true, (106769/1000000)⟩, ⟨45, true, (83089/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 77, [21, 6, 68], ⟨129, true, (22331/62500)⟩⟩, ⟨.polynomial 47, [46, 21, 72], ⟨135, true, (286307/500000)⟩⟩, ⟨.polynomial 24, [22, 7, 70], ⟨139, true, (240753/500000)⟩⟩, ⟨.polynomial 26, [75, 7, 71], ⟨149, true, (351679/1000000)⟩⟩, ⟨.polynomial 27, [35], ⟨134, false, (604577/1000000)⟩⟩, ⟨.polynomial 68, [3], ⟨345, false, (213693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [72, 81, 49, 93, 9, 84], ⟨346, true, (116799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [73, 82, 50, 94, 95, 5], ⟨356, true, (161693/1000000)⟩⟩]
def state31 : List Endpoint := [⟨356, true, (161693/1000000)⟩, ⟨346, true, (116799/1000000)⟩, ⟨345, false, (213693/500000)⟩, ⟨134, false, (604577/1000000)⟩, ⟨149, true, (351679/1000000)⟩, ⟨139, true, (240753/500000)⟩, ⟨135, true, (286307/500000)⟩, ⟨129, true, (22331/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [74, 83, 51, 95, 10, 5], ⟨369, true, (14057/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [72, 77, 93, 31, 100, 9, 26], ⟨257, true, (21329/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [73, 78, 94, 32, 40, 9], ⟨279, true, (106773/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [74, 79, 95, 33, 99, 9, 27], ⟨357, true, (62229/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [75, 80, 96, 34, 52, 69], ⟨137, false, (954/3125)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [76, 81, 97, 35, 20, 44, 86], ⟨457, true, (105263/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [75, 6, 26, 97, 104, 54, 15], ⟨16, true, (211291/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [71, 86, 87, 1, 38, 16], ⟨17, true, (33129/250000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (33129/250000)⟩, ⟨16, true, (211291/1000000)⟩, ⟨457, true, (105263/500000)⟩, ⟨137, false, (954/3125)⟩, ⟨357, true, (62229/200000)⟩, ⟨279, true, (106773/1000000)⟩, ⟨257, true, (21329/100000)⟩, ⟨369, true, (14057/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨17, true, (33129/250000)⟩, ⟨16, true, (211291/1000000)⟩, ⟨457, true, (105263/500000)⟩, ⟨137, false, (954/3125)⟩, ⟨357, true, (62229/200000)⟩, ⟨279, true, (106773/1000000)⟩, ⟨257, true, (21329/100000)⟩, ⟨369, true, (14057/100000)⟩, ⟨346, true, (116799/1000000)⟩, ⟨345, false, (213693/500000)⟩, ⟨134, false, (604577/1000000)⟩, ⟨149, true, (351679/1000000)⟩, ⟨135, true, (286307/500000)⟩, ⟨125, true, (57603/125000)⟩, ⟨379, true, (109599/500000)⟩, ⟨57, true, (83137/500000)⟩, ⟨58, true, (87987/200000)⟩, ⟨46, true, (146373/1000000)⟩, ⟨269, true, (200157/1000000)⟩, ⟨256, true, (194617/1000000)⟩, ⟨89, true, (83017/200000)⟩, ⟨69, true, (123703/500000)⟩, ⟨359, true, (125983/1000000)⟩, ⟨14, true, (403097/1000000)⟩, ⟨148, true, (181393/1000000)⟩, ⟨358, true, (37243/250000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 21, 24, 25, 26, 27, 28, 30, 31, 32, 39, 40, 42, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [30, 44, 45, 2, 54, 13], ⟨127, true, (9853/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [31, 45, 46, 3, 52, 13], ⟨137, true, (169361/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [32, 46, 47, 4, 51, 24, 33], ⟨379, false, (400347/1000000)⟩⟩, ⟨.polynomial 29, [63, 20, 11], ⟨34, true, (89043/250000)⟩⟩, ⟨.polynomial 30, [64, 5, 52], ⟨13, true, (397291/1000000)⟩⟩, ⟨.polynomial 60, [65, 26, 12], ⟨39, true, (30061/62500)⟩⟩, ⟨.polynomial 31, [21, 6, 50], ⟨15, true, (39179/100000)⟩⟩, ⟨.polynomial 0, [7, 64, 48], ⟨19, true, (79629/250000)⟩⟩]
def state33 : List Endpoint := [⟨19, true, (79629/250000)⟩, ⟨15, true, (39179/100000)⟩, ⟨39, true, (30061/62500)⟩, ⟨13, true, (397291/1000000)⟩, ⟨34, true, (89043/250000)⟩, ⟨379, false, (400347/1000000)⟩, ⟨137, true, (169361/1000000)⟩, ⟨127, true, (9853/62500)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 69, [64, 26, 15], ⟨239, true, (433727/1000000)⟩⟩, ⟨.polynomial 33, [15, 8, 53], ⟨125, true, (231969/500000)⟩⟩, ⟨.polynomial 70, [9, 15, 51], ⟨129, true, (357421/1000000)⟩⟩, ⟨.polynomial 34, [15, 9, 55], ⟨135, true, (286753/500000)⟩⟩, ⟨.polynomial 51, [10, 26, 53], ⟨139, true, (481559/1000000)⟩⟩, ⟨.polynomial 1, [15, 58, 57], ⟨145, true, (198263/500000)⟩⟩, ⟨.polynomial 71, [77, 34, 41, 6, 51], ⟨29, true, (137353/1000000)⟩⟩, ⟨.polynomial 61, [10, 31, 74, 8, 55], ⟨18, true, (332779/1000000)⟩⟩]
def state34 : List Endpoint := [⟨18, true, (332779/1000000)⟩, ⟨29, true, (137353/1000000)⟩, ⟨145, true, (198263/500000)⟩, ⟨139, true, (481559/1000000)⟩, ⟨135, true, (286753/500000)⟩, ⟨129, true, (357421/1000000)⟩, ⟨125, true, (231969/500000)⟩, ⟨239, true, (433727/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 4, [12, 64, 76, 67, 55], ⟨346, true, (116819/1000000)⟩⟩, ⟨.polynomial 35, [12, 42, 76, 5, 57], ⟨138, true, (128379/500000)⟩⟩, ⟨.polynomial 72, [78, 5, 12, 66, 57], ⟨369, true, (70389/500000)⟩⟩, ⟨.polynomial 36, [71, 1, 69, 7, 29], ⟨358, true, (30071/200000)⟩⟩, ⟨.polynomial 62, [16, 44, 43, 70, 30], ⟨48, true, (16887/100000)⟩⟩, ⟨.polynomial 73, [72, 68, 71, 7, 30], ⟨148, true, (22823/125000)⟩⟩, ⟨.polynomial 7, [17, 33, 14, 73, 53], ⟨14, true, (20339/50000)⟩⟩, ⟨.polynomial 74, [0, 67, 16, 68, 53], ⟨17, true, (66613/500000)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (66613/500000)⟩, ⟨14, true, (20339/50000)⟩, ⟨148, true, (22823/125000)⟩, ⟨48, true, (16887/100000)⟩, ⟨358, true, (30071/200000)⟩, ⟨369, true, (70389/500000)⟩, ⟨138, true, (128379/500000)⟩, ⟨346, true, (116819/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 9, [78, 68, 14, 69, 54], ⟨127, true, (19771/125000)⟩⟩, ⟨.polynomial 10, [76, 69, 13, 70, 55], ⟨137, true, (16951/100000)⟩⟩, ⟨.polynomial 75, [11, 67, 83, 15, 62], ⟨279, true, (10733/100000)⟩⟩, ⟨.polynomial 63, [21, 69, 84, 49, 24], ⟨59, true, (28199/200000)⟩⟩, ⟨.polynomial 76, [19, 70, 1, 50, 25], ⟨259, true, (134529/1000000)⟩⟩, ⟨.polynomial 41, [78, 72, 16, 75, 58], ⟨359, true, (63139/500000)⟩⟩, ⟨.polynomial 54, [41, 90, 17, 47, 79, 31, 40], ⟨69, true, (31393/125000)⟩⟩, ⟨.polynomial 64, [42, 90, 18, 10, 80, 15, 41], ⟨89, true, (2647/6250)⟩⟩]
def state36 : List Endpoint := [⟨89, true, (2647/6250)⟩, ⟨69, true, (31393/125000)⟩, ⟨359, true, (63139/500000)⟩, ⟨259, true, (134529/1000000)⟩, ⟨59, true, (28199/200000)⟩, ⟨279, true, (10733/100000)⟩, ⟨137, true, (16951/100000)⟩, ⟨127, true, (19771/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [20, 94, 25, 88, 27, 51, 72], ⟨126, true, (12233/62500)⟩⟩, ⟨.polynomial 44, [85, 0, 19, 89, 21, 86, 43], ⟨256, true, (98291/500000)⟩⟩, ⟨.polynomial 65, [45, 90, 21, 87, 83, 1, 44], ⟨269, true, (40541/200000)⟩⟩, ⟨.polynomial 13, [100, 83, 88, 30, 97, 86, 68], ⟨46, true, (9183/62500)⟩⟩, ⟨.polynomial 57, [97, 14, 16, 13, 95, 22, 46], ⟨58, true, (89019/200000)⟩⟩, ⟨.polynomial 66, [79, 14, 94, 23, 9, 82, 66], ⟨57, true, (16753/100000)⟩⟩, ⟨.polynomial 45, [34, 82, 90, 14, 99, 83, 41], ⟨45, true, (3347/10000)⟩⟩, ⟨.polynomial 18, [100, 80, 27, 96, 34, 81, 77], ⟨379, true, (21993/100000)⟩⟩]
def state37 : List Endpoint := [⟨379, true, (21993/100000)⟩, ⟨45, true, (3347/10000)⟩, ⟨57, true, (16753/100000)⟩, ⟨58, true, (89019/200000)⟩, ⟨46, true, (9183/62500)⟩, ⟨269, true, (40541/200000)⟩, ⟨256, true, (98291/500000)⟩, ⟨126, true, (12233/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨379, true, (21993/100000)⟩, ⟨45, true, (3347/10000)⟩, ⟨57, true, (16753/100000)⟩, ⟨58, true, (89019/200000)⟩, ⟨46, true, (9183/62500)⟩, ⟨269, true, (40541/200000)⟩, ⟨256, true, (98291/500000)⟩, ⟨89, true, (2647/6250)⟩, ⟨69, true, (31393/125000)⟩, ⟨359, true, (63139/500000)⟩, ⟨259, true, (134529/1000000)⟩, ⟨279, true, (10733/100000)⟩, ⟨137, true, (16951/100000)⟩, ⟨127, true, (19771/125000)⟩, ⟨17, true, (66613/500000)⟩, ⟨14, true, (20339/50000)⟩, ⟨148, true, (22823/125000)⟩, ⟨358, true, (30071/200000)⟩, ⟨369, true, (70389/500000)⟩, ⟨346, true, (116819/1000000)⟩, ⟨29, true, (137353/1000000)⟩, ⟨145, true, (198263/500000)⟩, ⟨13, true, (397291/1000000)⟩, ⟨16, true, (211291/1000000)⟩, ⟨357, true, (62229/200000)⟩, ⟨257, true, (21329/100000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 26, 35, 41, 44, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 78, [1, 41, 21, 57, 15, 42, 38], ⟨479, true, (83221/500000)⟩⟩, ⟨.polynomial 20, [61, 5, 20], ⟨34, true, (356747/1000000)⟩⟩, ⟨.polynomial 58, [62, 10, 20], ⟨39, true, (242461/500000)⟩⟩, ⟨.polynomial 46, [5, 17, 47], ⟨15, true, (98439/250000)⟩⟩, ⟨.polynomial 23, [29, 17, 48], ⟨125, true, (232229/500000)⟩⟩, ⟨.polynomial 77, [18, 16, 46], ⟨129, true, (179249/500000)⟩⟩, ⟨.polynomial 47, [30, 18, 50], ⟨135, true, (114731/200000)⟩⟩, ⟨.polynomial 24, [19, 7, 48], ⟨139, true, (12061/25000)⟩⟩]
def state38 : List Endpoint := [⟨139, true, (12061/25000)⟩, ⟨135, true, (114731/200000)⟩, ⟨129, true, (179249/500000)⟩, ⟨125, true, (232229/500000)⟩, ⟨15, true, (98439/250000)⟩, ⟨39, true, (242461/500000)⟩, ⟨34, true, (356747/1000000)⟩, ⟨479, true, (83221/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [53, 7, 49], ⟨149, true, (176221/500000)⟩⟩, ⟨.polynomial 27, [30], ⟨134, false, (301737/500000)⟩⟩, ⟨.polynomial 68, [3], ⟨345, false, (85269/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [50, 59, 34, 71, 9, 62], ⟨346, true, (116903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [51, 60, 35, 72, 73, 5], ⟨356, true, (32369/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [52, 61, 36, 73, 10, 5], ⟨369, true, (35371/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [50, 55, 71, 28, 78, 9, 24], ⟨257, true, (53823/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [51, 56, 72, 29, 35, 9], ⟨279, true, (107563/1000000)⟩⟩]
def state39 : List Endpoint := [⟨279, true, (107563/1000000)⟩, ⟨257, true, (53823/250000)⟩, ⟨369, true, (35371/250000)⟩, ⟨356, true, (32369/200000)⟩, ⟨346, true, (116903/1000000)⟩, ⟨345, false, (85269/200000)⟩, ⟨134, false, (301737/500000)⟩, ⟨149, true, (176221/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [52, 57, 73, 30, 77, 9, 25], ⟨357, true, (155769/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [53, 58, 74, 31, 39, 48], ⟨137, false, (304457/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [54, 59, 75, 32, 19, 39, 64], ⟨457, true, (105637/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [53, 6, 25, 75, 82, 41, 15], ⟨16, true, (213449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [50, 64, 65, 1, 35, 16], ⟨17, true, (66777/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [51, 65, 66, 2, 75, 16], ⟨127, true, (79127/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [52, 66, 67, 3, 73, 15], ⟨137, true, (33907/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [53, 67, 68, 4, 72, 32, 54], ⟨379, false, (200149/500000)⟩⟩]
def state40 : List Endpoint := [⟨379, false, (200149/500000)⟩, ⟨137, true, (33907/200000)⟩, ⟨127, true, (79127/500000)⟩, ⟨17, true, (66777/500000)⟩, ⟨16, true, (213449/1000000)⟩, ⟨457, true, (105637/500000)⟩, ⟨137, false, (304457/1000000)⟩, ⟨357, true, (155769/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 29, [84, 28, 12], ⟨34, true, (356831/1000000)⟩⟩, ⟨.polynomial 30, [85, 5, 73], ⟨13, true, (399449/1000000)⟩⟩, ⟨.polynomial 60, [86, 34, 12], ⟨39, true, (121407/250000)⟩⟩, ⟨.polynomial 31, [29, 6, 71], ⟨15, true, (98521/250000)⟩⟩, ⟨.polynomial 0, [7, 85, 69], ⟨19, true, (159777/500000)⟩⟩, ⟨.polynomial 69, [85, 34, 15], ⟨239, true, (437189/1000000)⟩⟩, ⟨.polynomial 33, [15, 8, 74], ⟨125, true, (233273/500000)⟩⟩, ⟨.polynomial 70, [9, 15, 72], ⟨129, true, (358817/1000000)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (358817/1000000)⟩, ⟨125, true, (233273/500000)⟩, ⟨239, true, (437189/1000000)⟩, ⟨19, true, (159777/500000)⟩, ⟨15, true, (98521/250000)⟩, ⟨39, true, (121407/250000)⟩, ⟨13, true, (399449/1000000)⟩, ⟨34, true, (356831/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 34, [15, 9, 76], ⟨135, true, (574073/1000000)⟩⟩, ⟨.polynomial 51, [10, 33, 74], ⟨139, true, (96493/200000)⟩⟩, ⟨.polynomial 1, [15, 79, 78], ⟨145, true, (198637/500000)⟩⟩, ⟨.polynomial 71, [98, 42, 62, 6, 72], ⟨29, true, (27737/200000)⟩⟩, ⟨.polynomial 61, [10, 39, 95, 8, 76], ⟨18, true, (67411/200000)⟩⟩, ⟨.polynomial 4, [12, 85, 97, 88, 76], ⟨346, true, (29229/250000)⟩⟩, ⟨.polynomial 35, [12, 55, 97, 5, 78], ⟨138, true, (257967/1000000)⟩⟩, ⟨.polynomial 72, [99, 5, 12, 87, 78], ⟨369, true, (141591/1000000)⟩⟩]
def state42 : List Endpoint := [⟨369, true, (141591/1000000)⟩, ⟨138, true, (257967/1000000)⟩, ⟨346, true, (29229/250000)⟩, ⟨18, true, (67411/200000)⟩, ⟨29, true, (27737/200000)⟩, ⟨145, true, (198637/500000)⟩, ⟨139, true, (96493/200000)⟩, ⟨135, true, (574073/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨369, true, (141591/1000000)⟩, ⟨138, true, (257967/1000000)⟩, ⟨346, true, (29229/250000)⟩, ⟨18, true, (67411/200000)⟩, ⟨29, true, (27737/200000)⟩, ⟨145, true, (198637/500000)⟩, ⟨139, true, (96493/200000)⟩, ⟨135, true, (574073/1000000)⟩, ⟨129, true, (358817/1000000)⟩, ⟨125, true, (233273/500000)⟩, ⟨239, true, (437189/1000000)⟩, ⟨19, true, (159777/500000)⟩, ⟨15, true, (98521/250000)⟩, ⟨39, true, (121407/250000)⟩, ⟨13, true, (399449/1000000)⟩, ⟨34, true, (356831/1000000)⟩, ⟨379, false, (200149/500000)⟩, ⟨16, true, (213449/1000000)⟩, ⟨137, false, (304457/1000000)⟩, ⟨357, true, (155769/500000)⟩, ⟨257, true, (53823/250000)⟩, ⟨345, false, (85269/200000)⟩, ⟨134, false, (301737/500000)⟩, ⟨149, true, (176221/500000)⟩, ⟨46, true, (9183/62500)⟩, ⟨256, true, (98291/500000)⟩, ⟨359, true, (63139/500000)⟩, ⟨14, true, (20339/50000)⟩, ⟨148, true, (22823/125000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 23, 25, 29, 30, 31, 44, 46, 49, 55, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [55, 1, 53, 7, 22], ⟨358, true, (15101/100000)⟩⟩, ⟨.polynomial 62, [16, 29, 28, 54, 23], ⟨48, true, (21331/125000)⟩⟩, ⟨.polynomial 73, [56, 52, 55, 7, 23], ⟨148, true, (183193/1000000)⟩⟩, ⟨.polynomial 7, [17, 26, 14, 57, 37], ⟨14, true, (102247/250000)⟩⟩, ⟨.polynomial 74, [0, 51, 16, 52, 37], ⟨17, true, (133977/1000000)⟩⟩, ⟨.polynomial 9, [62, 52, 14, 53, 38], ⟨127, true, (158603/1000000)⟩⟩, ⟨.polynomial 10, [60, 53, 13, 54, 39], ⟨137, true, (33921/200000)⟩⟩, ⟨.polynomial 75, [11, 51, 67, 15, 46], ⟨279, true, (53961/500000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (53961/500000)⟩, ⟨137, true, (33921/200000)⟩, ⟨127, true, (158603/1000000)⟩, ⟨17, true, (133977/1000000)⟩, ⟨14, true, (102247/250000)⟩, ⟨148, true, (183193/1000000)⟩, ⟨48, true, (21331/125000)⟩, ⟨358, true, (15101/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 63, [21, 53, 68, 34, 24], ⟨59, true, (71081/500000)⟩⟩, ⟨.polynomial 76, [19, 54, 1, 35, 25], ⟨259, true, (27123/200000)⟩⟩, ⟨.polynomial 41, [62, 56, 16, 59, 42], ⟨359, true, (63219/500000)⟩⟩, ⟨.polynomial 54, [34, 74, 17, 35, 63, 28, 33], ⟨69, true, (253207/1000000)⟩⟩, ⟨.polynomial 64, [35, 74, 18, 10, 64, 15, 34], ⟨89, true, (427953/1000000)⟩⟩, ⟨.polynomial 43, [20, 78, 25, 72, 27, 38, 56], ⟨126, true, (197451/1000000)⟩⟩, ⟨.polynomial 44, [69, 0, 19, 73, 21, 70, 36], ⟨256, true, (98781/500000)⟩⟩, ⟨.polynomial 65, [38, 74, 21, 71, 67, 1, 37], ⟨269, true, (20399/100000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (20399/100000)⟩, ⟨256, true, (98781/500000)⟩, ⟨126, true, (197451/1000000)⟩, ⟨89, true, (427953/1000000)⟩, ⟨69, true, (253207/1000000)⟩, ⟨359, true, (63219/500000)⟩, ⟨259, true, (27123/200000)⟩, ⟨59, true, (71081/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 13, [84, 67, 72, 30, 81, 70, 52], ⟨46, true, (147243/1000000)⟩⟩, ⟨.polynomial 57, [81, 14, 16, 13, 79, 22, 39], ⟨58, true, (447787/1000000)⟩⟩, ⟨.polynomial 66, [63, 14, 78, 23, 9, 66, 50], ⟨57, true, (84131/500000)⟩⟩, ⟨.polynomial 45, [34, 66, 74, 14, 83, 67, 37], ⟨45, true, (336167/1000000)⟩⟩, ⟨.polynomial 18, [84, 64, 27, 80, 34, 65, 61], ⟨379, true, (220329/1000000)⟩⟩, ⟨.polynomial 78, [1, 65, 26, 81, 17, 66, 62], ⟨479, true, (167089/1000000)⟩⟩, ⟨.polynomial 20, [85, 5, 24], ⟨34, true, (357159/1000000)⟩⟩, ⟨.polynomial 58, [86, 11, 23], ⟨39, true, (243899/500000)⟩⟩]
def state45 : List Endpoint := [⟨39, true, (243899/500000)⟩, ⟨34, true, (357159/1000000)⟩, ⟨479, true, (167089/1000000)⟩, ⟨379, true, (220329/1000000)⟩, ⟨45, true, (336167/1000000)⟩, ⟨57, true, (84131/500000)⟩, ⟨58, true, (447787/1000000)⟩, ⟨46, true, (147243/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [5, 19, 71], ⟨15, true, (395239/1000000)⟩⟩, ⟨.polynomial 23, [45, 19, 72], ⟨125, true, (93379/200000)⟩⟩, ⟨.polynomial 77, [20, 18, 70], ⟨129, true, (14381/40000)⟩⟩, ⟨.polynomial 47, [46, 20, 74], ⟨135, true, (574143/1000000)⟩⟩, ⟨.polynomial 24, [21, 7, 72], ⟨139, true, (241467/500000)⟩⟩, ⟨.polynomial 26, [77, 7, 73], ⟨149, true, (353089/1000000)⟩⟩, ⟨.polynomial 27, [35], ⟨134, false, (301363/500000)⟩⟩, ⟨.polynomial 68, [3], ⟨345, false, (425857/1000000)⟩⟩]
def state46 : List Endpoint := [⟨345, false, (425857/1000000)⟩, ⟨134, false, (301363/500000)⟩, ⟨149, true, (353089/1000000)⟩, ⟨139, true, (241467/500000)⟩, ⟨135, true, (574143/1000000)⟩, ⟨129, true, (14381/40000)⟩, ⟨125, true, (93379/200000)⟩, ⟨15, true, (395239/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨345, false, (425857/1000000)⟩, ⟨134, false, (301363/500000)⟩, ⟨149, true, (353089/1000000)⟩, ⟨139, true, (241467/500000)⟩, ⟨135, true, (574143/1000000)⟩, ⟨129, true, (14381/40000)⟩, ⟨125, true, (93379/200000)⟩, ⟨15, true, (395239/1000000)⟩, ⟨39, true, (243899/500000)⟩, ⟨34, true, (357159/1000000)⟩, ⟨379, true, (220329/1000000)⟩, ⟨45, true, (336167/1000000)⟩, ⟨57, true, (84131/500000)⟩, ⟨58, true, (447787/1000000)⟩, ⟨46, true, (147243/1000000)⟩, ⟨269, true, (20399/100000)⟩, ⟨256, true, (98781/500000)⟩, ⟨89, true, (427953/1000000)⟩, ⟨69, true, (253207/1000000)⟩, ⟨359, true, (63219/500000)⟩, ⟨259, true, (27123/200000)⟩, ⟨17, true, (133977/1000000)⟩, ⟨14, true, (102247/250000)⟩, ⟨148, true, (183193/1000000)⟩, ⟨358, true, (15101/100000)⟩, ⟨29, true, (27737/200000)⟩, ⟨145, true, (198637/500000)⟩, ⟨13, true, (399449/1000000)⟩, ⟨16, true, (213449/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 27, 28, 29, 31, 36, 37, 46, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [42, 51, 28, 63, 9, 54], ⟨346, true, (29241/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [43, 52, 29, 64, 65, 5], ⟨356, true, (40479/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [44, 53, 30, 65, 10, 5], ⟨369, true, (141977/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [42, 47, 63, 24, 70, 9, 23], ⟨257, true, (54109/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [43, 48, 64, 25, 29, 9], ⟨279, true, (4323/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [44, 49, 65, 26, 69, 9, 24], ⟨357, true, (155867/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [45, 50, 66, 27, 33, 40], ⟨137, false, (303989/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [46, 51, 67, 28, 18, 33, 56], ⟨457, true, (42351/200000)⟩⟩]
def state47 : List Endpoint := [⟨457, true, (42351/200000)⟩, ⟨137, false, (303989/1000000)⟩, ⟨357, true, (155867/500000)⟩, ⟨279, true, (4323/40000)⟩, ⟨257, true, (54109/250000)⟩, ⟨369, true, (141977/1000000)⟩, ⟨356, true, (40479/250000)⟩, ⟨346, true, (29241/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [45, 6, 24, 67, 74, 35, 15], ⟨16, true, (26829/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [42, 56, 57, 1, 31, 16], ⟨17, true, (13417/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [43, 57, 58, 2, 67, 16], ⟨127, true, (158661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [44, 58, 59, 3, 65, 15], ⟨137, true, (10601/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [45, 59, 60, 4, 64, 31, 46], ⟨379, false, (400271/1000000)⟩⟩, ⟨.polynomial 29, [76, 27, 12], ⟨34, true, (357207/1000000)⟩⟩, ⟨.polynomial 30, [77, 5, 65], ⟨13, true, (50079/125000)⟩⟩, ⟨.polynomial 60, [78, 33, 12], ⟨39, true, (61023/125000)⟩⟩]
def state48 : List Endpoint := [⟨39, true, (61023/125000)⟩, ⟨13, true, (50079/125000)⟩, ⟨34, true, (357207/1000000)⟩, ⟨379, false, (400271/1000000)⟩, ⟨137, true, (10601/62500)⟩, ⟨127, true, (158661/1000000)⟩, ⟨17, true, (13417/100000)⟩, ⟨16, true, (26829/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 31, [28, 6, 63], ⟨15, true, (49429/125000)⟩⟩, ⟨.polynomial 0, [7, 77, 61], ⟨19, true, (32017/100000)⟩⟩, ⟨.polynomial 69, [77, 33, 15], ⟨239, true, (438967/1000000)⟩⟩, ⟨.polynomial 33, [15, 8, 66], ⟨125, true, (468097/1000000)⟩⟩, ⟨.polynomial 70, [9, 15, 64], ⟨129, true, (44967/125000)⟩⟩, ⟨.polynomial 34, [15, 9, 68], ⟨135, true, (11487/20000)⟩⟩, ⟨.polynomial 51, [10, 32, 66], ⟨139, true, (96589/200000)⟩⟩, ⟨.polynomial 1, [15, 71, 70], ⟨145, true, (79551/200000)⟩⟩]
def state49 : List Endpoint := [⟨145, true, (79551/200000)⟩, ⟨139, true, (96589/200000)⟩, ⟨135, true, (11487/20000)⟩, ⟨129, true, (44967/125000)⟩, ⟨125, true, (468097/1000000)⟩, ⟨239, true, (438967/1000000)⟩, ⟨19, true, (32017/100000)⟩, ⟨15, true, (49429/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 71, [90, 41, 54, 6, 64], ⟨29, true, (34851/250000)⟩⟩, ⟨.polynomial 61, [10, 38, 87, 8, 68], ⟨18, true, (21211/62500)⟩⟩, ⟨.polynomial 4, [12, 77, 89, 80, 68], ⟨346, true, (116971/1000000)⟩⟩, ⟨.polynomial 35, [12, 51, 89, 5, 70], ⟨138, true, (129287/500000)⟩⟩, ⟨.polynomial 72, [91, 5, 12, 79, 70], ⟨369, true, (28407/200000)⟩⟩, ⟨.polynomial 36, [84, 1, 82, 7, 30], ⟨358, true, (151387/1000000)⟩⟩, ⟨.polynomial 62, [16, 53, 52, 83, 31], ⟨48, true, (42919/250000)⟩⟩, ⟨.polynomial 73, [85, 81, 84, 7, 31], ⟨148, true, (45877/250000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (45877/250000)⟩, ⟨48, true, (42919/250000)⟩, ⟨358, true, (151387/1000000)⟩, ⟨369, true, (28407/200000)⟩, ⟨138, true, (129287/500000)⟩, ⟨346, true, (116971/1000000)⟩, ⟨18, true, (21211/62500)⟩, ⟨29, true, (34851/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨148, true, (45877/250000)⟩, ⟨48, true, (42919/250000)⟩, ⟨358, true, (151387/1000000)⟩, ⟨369, true, (28407/200000)⟩, ⟨346, true, (116971/1000000)⟩, ⟨18, true, (21211/62500)⟩, ⟨29, true, (34851/250000)⟩, ⟨145, true, (79551/200000)⟩, ⟨139, true, (96589/200000)⟩, ⟨135, true, (11487/20000)⟩, ⟨129, true, (44967/125000)⟩, ⟨125, true, (468097/1000000)⟩, ⟨239, true, (438967/1000000)⟩, ⟨19, true, (32017/100000)⟩, ⟨15, true, (49429/125000)⟩, ⟨39, true, (61023/125000)⟩, ⟨13, true, (50079/125000)⟩, ⟨34, true, (357207/1000000)⟩, ⟨379, false, (400271/1000000)⟩, ⟨16, true, (26829/125000)⟩, ⟨137, false, (303989/1000000)⟩, ⟨357, true, (155867/500000)⟩, ⟨257, true, (54109/250000)⟩, ⟨134, false, (301363/500000)⟩, ⟨149, true, (353089/1000000)⟩, ⟨46, true, (147243/1000000)⟩, ⟨256, true, (98781/500000)⟩, ⟨359, true, (63219/500000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 26, 28, 33, 34, 46, 48, 51, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 7, [16, 24, 13, 53, 33], ⟨14, true, (410363/1000000)⟩⟩, ⟨.polynomial 74, [0, 47, 15, 48, 33], ⟨17, true, (4201/31250)⟩⟩, ⟨.polynomial 9, [58, 48, 13, 49, 34], ⟨127, true, (158861/1000000)⟩⟩, ⟨.polynomial 10, [56, 49, 12, 50, 35], ⟨137, true, (169651/1000000)⟩⟩, ⟨.polynomial 75, [10, 47, 63, 14, 42], ⟨279, true, (108277/1000000)⟩⟩, ⟨.polynomial 63, [20, 49, 64, 32, 23], ⟨59, true, (71401/500000)⟩⟩, ⟨.polynomial 76, [18, 50, 1, 33, 24], ⟨259, true, (136193/1000000)⟩⟩, ⟨.polynomial 41, [58, 52, 15, 55, 38], ⟨359, true, (126523/1000000)⟩⟩]
def state51 : List Endpoint := [⟨359, true, (126523/1000000)⟩, ⟨259, true, (136193/1000000)⟩, ⟨59, true, (71401/500000)⟩, ⟨279, true, (108277/1000000)⟩, ⟨137, true, (169651/1000000)⟩, ⟨127, true, (158861/1000000)⟩, ⟨17, true, (4201/31250)⟩, ⟨14, true, (410363/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [32, 70, 16, 33, 59, 27, 31], ⟨69, true, (254443/1000000)⟩⟩, ⟨.polynomial 64, [33, 70, 17, 10, 60, 14, 32], ⟨89, true, (43063/100000)⟩⟩, ⟨.polynomial 43, [19, 74, 24, 68, 26, 36, 52], ⟨126, true, (4959/25000)⟩⟩, ⟨.polynomial 44, [65, 0, 18, 69, 20, 66, 34], ⟨256, true, (3096/15625)⟩⟩, ⟨.polynomial 65, [36, 70, 20, 67, 63, 1, 35], ⟨269, true, (51191/250000)⟩⟩, ⟨.polynomial 13, [80, 63, 68, 29, 77, 66, 48], ⟨46, true, (18427/125000)⟩⟩, ⟨.polynomial 57, [77, 14, 16, 13, 75, 21, 37], ⟨58, true, (89889/200000)⟩⟩, ⟨.polynomial 66, [59, 14, 74, 22, 9, 62, 46], ⟨57, true, (33741/200000)⟩⟩]
def state52 : List Endpoint := [⟨57, true, (33741/200000)⟩, ⟨58, true, (89889/200000)⟩, ⟨46, true, (18427/125000)⟩, ⟨269, true, (51191/250000)⟩, ⟨256, true, (3096/15625)⟩, ⟨126, true, (4959/25000)⟩, ⟨89, true, (43063/100000)⟩, ⟨69, true, (254443/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 45, [33, 62, 70, 14, 79, 63, 36], ⟨45, true, (168509/500000)⟩⟩, ⟨.polynomial 18, [80, 60, 26, 76, 33, 61, 57], ⟨379, true, (110271/500000)⟩⟩, ⟨.polynomial 78, [1, 61, 25, 77, 17, 62, 58], ⟨479, true, (33497/200000)⟩⟩, ⟨.polynomial 20, [81, 5, 23], ⟨34, true, (357387/1000000)⟩⟩, ⟨.polynomial 58, [82, 11, 23], ⟨39, true, (244739/500000)⟩⟩, ⟨.polynomial 46, [5, 19, 67], ⟨15, true, (396137/1000000)⟩⟩, ⟨.polynomial 23, [44, 19, 68], ⟨125, true, (468297/1000000)⟩⟩, ⟨.polynomial 77, [20, 18, 66], ⟨129, true, (180069/500000)⟩⟩]
def state53 : List Endpoint := [⟨129, true, (180069/500000)⟩, ⟨125, true, (468297/1000000)⟩, ⟨15, true, (396137/1000000)⟩, ⟨39, true, (244739/500000)⟩, ⟨34, true, (357387/1000000)⟩, ⟨479, true, (33497/200000)⟩, ⟨379, true, (110271/500000)⟩, ⟨45, true, (168509/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 47, [45, 20, 70], ⟨135, true, (114877/200000)⟩⟩, ⟨.polynomial 24, [21, 7, 68], ⟨139, true, (483193/1000000)⟩⟩, ⟨.polynomial 26, [73, 7, 69], ⟨149, true, (70697/200000)⟩⟩, ⟨.polynomial 27, [34], ⟨134, false, (120449/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [69, 78, 47, 90, 8, 81], ⟨346, true, (116997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [70, 79, 48, 91, 92, 4], ⟨356, true, (5061/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [71, 80, 49, 92, 9, 4], ⟨369, true, (142261/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [69, 74, 90, 29, 97, 8, 24], ⟨257, true, (217067/1000000)⟩⟩]
def state54 : List Endpoint := [⟨257, true, (217067/1000000)⟩, ⟨369, true, (142261/1000000)⟩, ⟨356, true, (5061/31250)⟩, ⟨346, true, (116997/1000000)⟩, ⟨134, false, (120449/200000)⟩, ⟨149, true, (70697/200000)⟩, ⟨139, true, (483193/1000000)⟩, ⟨135, true, (114877/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨257, true, (217067/1000000)⟩, ⟨369, true, (142261/1000000)⟩, ⟨356, true, (5061/31250)⟩, ⟨346, true, (116997/1000000)⟩, ⟨134, false, (120449/200000)⟩, ⟨149, true, (70697/200000)⟩, ⟨135, true, (114877/200000)⟩, ⟨129, true, (180069/500000)⟩, ⟨125, true, (468297/1000000)⟩, ⟨15, true, (396137/1000000)⟩, ⟨379, true, (110271/500000)⟩, ⟨45, true, (168509/500000)⟩, ⟨57, true, (33741/200000)⟩, ⟨58, true, (89889/200000)⟩, ⟨46, true, (18427/125000)⟩, ⟨269, true, (51191/250000)⟩, ⟨256, true, (3096/15625)⟩, ⟨89, true, (43063/100000)⟩, ⟨69, true, (254443/1000000)⟩, ⟨359, true, (126523/1000000)⟩, ⟨17, true, (4201/31250)⟩, ⟨14, true, (410363/1000000)⟩, ⟨148, true, (45877/250000)⟩, ⟨29, true, (34851/250000)⟩, ⟨145, true, (79551/200000)⟩, ⟨13, true, (50079/125000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 30, 31, 32, 38, 39, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [36, 41, 57, 20, 23, 7], ⟨279, true, (27091/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [37, 42, 58, 21, 62, 7, 20], ⟨357, true, (62367/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [38, 43, 59, 22, 27, 33], ⟨137, false, (75933/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [39, 44, 60, 23, 14, 27, 49], ⟨457, true, (53011/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [38, 6, 20, 60, 67, 29, 13], ⟨16, true, (215313/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [35, 49, 50, 1, 26, 14], ⟨17, true, (134549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [36, 50, 51, 2, 60, 14], ⟨127, true, (31779/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [37, 51, 52, 3, 58, 13], ⟨137, true, (169657/1000000)⟩⟩]
def state55 : List Endpoint := [⟨137, true, (169657/1000000)⟩, ⟨127, true, (31779/200000)⟩, ⟨17, true, (134549/1000000)⟩, ⟨16, true, (215313/1000000)⟩, ⟨457, true, (53011/250000)⟩, ⟨137, false, (75933/250000)⟩, ⟨357, true, (62367/200000)⟩, ⟨279, true, (27091/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [38, 52, 53, 4, 57, 27, 39], ⟨379, false, (400257/1000000)⟩⟩, ⟨.polynomial 29, [69, 23, 12], ⟨34, true, (357413/1000000)⟩⟩, ⟨.polynomial 30, [70, 5, 58], ⟨13, true, (401313/1000000)⟩⟩, ⟨.polynomial 60, [71, 29, 12], ⟨39, true, (61213/125000)⟩⟩, ⟨.polynomial 31, [24, 6, 56], ⟨15, true, (198127/500000)⟩⟩, ⟨.polynomial 0, [7, 70, 54], ⟨19, true, (320549/1000000)⟩⟩, ⟨.polynomial 69, [70, 29, 15], ⟨239, true, (17601/40000)⟩⟩, ⟨.polynomial 33, [15, 8, 59], ⟨125, true, (234481/500000)⟩⟩]
def state56 : List Endpoint := [⟨125, true, (234481/500000)⟩, ⟨239, true, (17601/40000)⟩, ⟨19, true, (320549/1000000)⟩, ⟨15, true, (198127/500000)⟩, ⟨39, true, (61213/125000)⟩, ⟨13, true, (401313/1000000)⟩, ⟨34, true, (357413/1000000)⟩, ⟨379, false, (400257/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 70, [9, 15, 57], ⟨129, true, (360259/1000000)⟩⟩, ⟨.polynomial 34, [15, 9, 61], ⟨135, true, (143623/250000)⟩⟩, ⟨.polynomial 51, [10, 28, 59], ⟨139, true, (483199/1000000)⟩⟩, ⟨.polynomial 1, [15, 64, 63], ⟨145, true, (99511/250000)⟩⟩, ⟨.polynomial 71, [83, 37, 47, 6, 57], ⟨29, true, (437/3125)⟩⟩, ⟨.polynomial 61, [10, 34, 80, 8, 61], ⟨18, true, (340781/1000000)⟩⟩, ⟨.polynomial 4, [12, 70, 82, 73, 61], ⟨346, true, (117001/1000000)⟩⟩, ⟨.polynomial 72, [83, 4, 11, 71, 62], ⟨369, true, (71147/500000)⟩⟩]
def state57 : List Endpoint := [⟨369, true, (71147/500000)⟩, ⟨346, true, (117001/1000000)⟩, ⟨18, true, (340781/1000000)⟩, ⟨29, true, (437/3125)⟩, ⟨145, true, (99511/250000)⟩, ⟨139, true, (483199/1000000)⟩, ⟨135, true, (143623/250000)⟩, ⟨129, true, (360259/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 62, [14, 46, 45, 74, 28], ⟨48, true, (6891/40000)⟩⟩, ⟨.polynomial 7, [14, 30, 11, 76, 56], ⟨14, true, (82237/200000)⟩⟩, ⟨.polynomial 74, [0, 70, 13, 71, 56], ⟨17, true, (67353/500000)⟩⟩, ⟨.polynomial 9, [81, 71, 11, 72, 57], ⟨127, true, (79503/500000)⟩⟩, ⟨.polynomial 10, [79, 72, 10, 73, 58], ⟨137, true, (6787/40000)⟩⟩, ⟨.polynomial 75, [8, 70, 86, 12, 65], ⟨279, true, (21697/200000)⟩⟩, ⟨.polynomial 63, [18, 72, 87, 49, 21], ⟨59, true, (7159/50000)⟩⟩, ⟨.polynomial 76, [16, 73, 1, 50, 22], ⟨259, true, (34133/250000)⟩⟩]
def state58 : List Endpoint := [⟨259, true, (34133/250000)⟩, ⟨59, true, (7159/50000)⟩, ⟨279, true, (21697/200000)⟩, ⟨137, true, (6787/40000)⟩, ⟨127, true, (79503/500000)⟩, ⟨17, true, (67353/500000)⟩, ⟨14, true, (82237/200000)⟩, ⟨48, true, (6891/40000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨259, true, (34133/250000)⟩, ⟨59, true, (7159/50000)⟩, ⟨279, true, (21697/200000)⟩, ⟨137, true, (6787/40000)⟩, ⟨127, true, (79503/500000)⟩, ⟨17, true, (67353/500000)⟩, ⟨14, true, (82237/200000)⟩, ⟨48, true, (6891/40000)⟩, ⟨369, true, (71147/500000)⟩, ⟨346, true, (117001/1000000)⟩, ⟨18, true, (340781/1000000)⟩, ⟨29, true, (437/3125)⟩, ⟨145, true, (99511/250000)⟩, ⟨139, true, (483199/1000000)⟩, ⟨135, true, (143623/250000)⟩, ⟨15, true, (198127/500000)⟩, ⟨13, true, (401313/1000000)⟩, ⟨34, true, (357413/1000000)⟩, ⟨16, true, (215313/1000000)⟩, ⟨137, false, (75933/250000)⟩, ⟨357, true, (62367/200000)⟩, ⟨257, true, (217067/1000000)⟩, ⟨134, false, (120449/200000)⟩, ⟨149, true, (70697/200000)⟩, ⟨46, true, (18427/125000)⟩, ⟨256, true, (3096/15625)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35381209267/200000000000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 21, 22, 27, 29, 30, 32, 36, 37, 46, 48, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 41, [49, 43, 13, 46, 29], ⟨359, true, (126569/1000000)⟩⟩, ⟨.polynomial 54, [24, 61, 14, 25, 50, 19, 23], ⟨69, true, (3987/15625)⟩⟩, ⟨.polynomial 64, [25, 61, 15, 9, 51, 12, 24], ⟨89, true, (432247/1000000)⟩⟩, ⟨.polynomial 43, [17, 65, 18, 59, 19, 28, 43], ⟨126, true, (12431/62500)⟩⟩, ⟨.polynomial 44, [56, 0, 16, 60, 18, 57, 26], ⟨256, true, (198499/1000000)⟩⟩, ⟨.polynomial 65, [28, 61, 18, 58, 54, 1, 27], ⟨269, true, (205233/1000000)⟩⟩, ⟨.polynomial 13, [71, 54, 59, 22, 68, 57, 39], ⟨46, true, (36879/250000)⟩⟩, ⟨.polynomial 66, [49, 13, 64, 19, 8, 52, 36], ⟨57, true, (168969/1000000)⟩⟩]
def state59 : List Endpoint := [⟨57, true, (168969/1000000)⟩, ⟨46, true, (36879/250000)⟩, ⟨269, true, (205233/1000000)⟩, ⟨256, true, (198499/1000000)⟩, ⟨126, true, (12431/62500)⟩, ⟨89, true, (432247/1000000)⟩, ⟨69, true, (3987/15625)⟩, ⟨359, true, (126569/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 45, [25, 52, 60, 13, 69, 53, 27], ⟨45, true, (168749/500000)⟩⟩, ⟨.polynomial 18, [70, 50, 23, 66, 25, 51, 47], ⟨379, true, (220663/1000000)⟩⟩, ⟨.polynomial 78, [1, 51, 22, 67, 16, 52, 48], ⟨479, true, (83859/500000)⟩⟩, ⟨.polynomial 20, [71, 4, 20], ⟨34, true, (357517/1000000)⟩⟩, ⟨.polynomial 58, [72, 10, 20], ⟨39, true, (245231/500000)⟩⟩, ⟨.polynomial 46, [5, 18, 57], ⟨15, true, (15867/40000)⟩⟩, ⟨.polynomial 23, [35, 18, 58], ⟨125, true, (469073/1000000)⟩⟩, ⟨.polynomial 77, [19, 17, 56], ⟨129, true, (360491/1000000)⟩⟩]
def state60 : List Endpoint := [⟨129, true, (360491/1000000)⟩, ⟨125, true, (469073/1000000)⟩, ⟨15, true, (15867/40000)⟩, ⟨39, true, (245231/500000)⟩, ⟨34, true, (357517/1000000)⟩, ⟨479, true, (83859/500000)⟩, ⟨379, true, (220663/1000000)⟩, ⟨45, true, (168749/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 47, [36, 19, 60], ⟨135, true, (57451/100000)⟩⟩, ⟨.polynomial 24, [20, 7, 58], ⟨139, true, (241669/500000)⟩⟩, ⟨.polynomial 26, [63, 7, 59], ⟨149, true, (176859/500000)⟩⟩, ⟨.polynomial 27, [31], ⟨134, false, (150489/250000)⟩⟩, ⟨.polynomial 68, [3], ⟨345, false, (42549/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [60, 69, 39, 81, 9, 72], ⟨346, true, (14627/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [61, 70, 40, 82, 83, 5], ⟨356, true, (16197/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [62, 71, 41, 83, 10, 5], ⟨369, true, (71213/500000)⟩⟩]
def state61 : List Endpoint := [⟨369, true, (71213/500000)⟩, ⟨356, true, (16197/100000)⟩, ⟨346, true, (14627/125000)⟩, ⟨345, false, (42549/100000)⟩, ⟨134, false, (150489/250000)⟩, ⟨149, true, (176859/500000)⟩, ⟨139, true, (241669/500000)⟩, ⟨135, true, (57451/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [60, 65, 81, 29, 88, 9, 24], ⟨257, true, (217427/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [61, 66, 82, 30, 36, 9], ⟨279, true, (21707/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [62, 67, 83, 31, 87, 9, 25], ⟨357, true, (19493/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [63, 68, 84, 32, 43, 58], ⟨137, false, (9487/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [64, 69, 85, 33, 19, 40, 74], ⟨457, true, (21221/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [63, 6, 24, 85, 92, 45, 15], ⟨16, true, (215717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [60, 74, 75, 1, 36, 16], ⟨17, true, (16847/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [61, 75, 76, 2, 85, 16], ⟨127, true, (9939/62500)⟩⟩]
def state62 : List Endpoint := [⟨127, true, (9939/62500)⟩, ⟨17, true, (16847/125000)⟩, ⟨16, true, (215717/1000000)⟩, ⟨457, true, (21221/100000)⟩, ⟨137, false, (9487/31250)⟩, ⟨357, true, (19493/62500)⟩, ⟨279, true, (21707/200000)⟩, ⟨257, true, (217427/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨127, true, (9939/62500)⟩, ⟨17, true, (16847/125000)⟩, ⟨16, true, (215717/1000000)⟩, ⟨457, true, (21221/100000)⟩, ⟨137, false, (9487/31250)⟩, ⟨357, true, (19493/62500)⟩, ⟨279, true, (21707/200000)⟩, ⟨257, true, (217427/1000000)⟩, ⟨369, true, (71213/500000)⟩, ⟨346, true, (14627/125000)⟩, ⟨345, false, (42549/100000)⟩, ⟨134, false, (150489/250000)⟩, ⟨149, true, (176859/500000)⟩, ⟨135, true, (57451/100000)⟩, ⟨379, true, (220663/1000000)⟩, ⟨57, true, (168969/1000000)⟩, ⟨46, true, (36879/250000)⟩, ⟨269, true, (205233/1000000)⟩, ⟨256, true, (198499/1000000)⟩, ⟨89, true, (432247/1000000)⟩, ⟨69, true, (3987/15625)⟩, ⟨359, true, (126569/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨149, false, (28831097751/55000000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨18, false, (186209/250000)⟩, ⟨15, false, (79482753023/125000000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨35, false, (426847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (7194285551/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨345, true, (73153/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (484131663047/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (41177023861/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 22, 24, 25, 26, 27, 29, 30, 31, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [26, 40, 41, 3, 47, 13], ⟨137, true, (84839/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [27, 41, 42, 4, 46, 22, 28], ⟨379, false, (1601/4000)⟩⟩, ⟨.polynomial 29, [57, 18, 11], ⟨34, true, (89383/250000)⟩⟩, ⟨.polynomial 30, [58, 5, 47], ⟨13, true, (401717/1000000)⟩⟩, ⟨.polynomial 60, [59, 24, 12], ⟨39, true, (245297/500000)⟩⟩, ⟨.polynomial 31, [20, 6, 45], ⟨15, true, (79349/200000)⟩⟩, ⟨.polynomial 0, [7, 59, 43], ⟨19, true, (40097/125000)⟩⟩, ⟨.polynomial 69, [59, 24, 15], ⟨239, true, (440659/1000000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (440659/1000000)⟩, ⟨19, true, (40097/125000)⟩, ⟨15, true, (79349/200000)⟩, ⟨39, true, (245297/500000)⟩, ⟨13, true, (401717/1000000)⟩, ⟨34, true, (89383/250000)⟩, ⟨379, false, (1601/4000)⟩, ⟨137, true, (84839/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 33, [15, 8, 48], ⟨125, true, (469451/1000000)⟩⟩, ⟨.polynomial 70, [9, 15, 46], ⟨129, true, (360559/1000000)⟩⟩, ⟨.polynomial 34, [15, 9, 50], ⟨135, true, (287283/500000)⟩⟩, ⟨.polynomial 51, [10, 25, 48], ⟨139, true, (483341/1000000)⟩⟩, ⟨.polynomial 1, [15, 53, 52], ⟨145, true, (39821/100000)⟩⟩, ⟨.polynomial 71, [71, 32, 36, 6, 46], ⟨29, true, (140103/1000000)⟩⟩, ⟨.polynomial 4, [11, 58, 69, 61, 49], ⟨346, true, (58509/500000)⟩⟩, ⟨.polynomial 79, [71, 59, 70, 4, 50], ⟨356, true, (80989/500000)⟩⟩]
def state64 : List Endpoint := [⟨356, true, (80989/500000)⟩, ⟨346, true, (58509/500000)⟩, ⟨29, true, (140103/1000000)⟩, ⟨145, true, (39821/100000)⟩, ⟨139, true, (483341/1000000)⟩, ⟨135, true, (287283/500000)⟩, ⟨129, true, (360559/1000000)⟩, ⟨125, true, (469451/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 73, [63, 59, 62, 3, 26], ⟨148, true, (91883/500000)⟩⟩, ⟨.polynomial 7, [13, 29, 10, 64, 44], ⟨14, true, (411673/1000000)⟩⟩, ⟨.polynomial 74, [0, 58, 12, 59, 44], ⟨17, true, (134869/1000000)⟩⟩, ⟨.polynomial 9, [69, 59, 10, 60, 45], ⟨127, true, (159087/1000000)⟩⟩, ⟨.polynomial 10, [67, 60, 9, 61, 46], ⟨137, true, (169687/1000000)⟩⟩, ⟨.polynomial 75, [7, 58, 74, 11, 53], ⟨279, true, (108607/1000000)⟩⟩, ⟨.polynomial 63, [17, 60, 75, 43, 20], ⟨59, true, (717/5000)⟩⟩, ⟨.polynomial 76, [15, 61, 1, 44, 21], ⟨259, true, (136733/1000000)⟩⟩]
def state65 : List Endpoint := [⟨259, true, (136733/1000000)⟩, ⟨59, true, (717/5000)⟩, ⟨279, true, (108607/1000000)⟩, ⟨137, true, (169687/1000000)⟩, ⟨127, true, (159087/1000000)⟩, ⟨17, true, (134869/1000000)⟩, ⟨14, true, (411673/1000000)⟩, ⟨148, true, (91883/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 43, [13, 81, 18, 76, 20, 42, 60], ⟨126, true, (199219/1000000)⟩⟩, ⟨.polynomial 44, [73, 0, 12, 77, 14, 74, 36], ⟨256, true, (19871/100000)⟩⟩, ⟨.polynomial 65, [38, 78, 14, 75, 71, 1, 37], ⟨269, true, (205513/1000000)⟩⟩, ⟨.polynomial 13, [86, 71, 76, 23, 84, 74, 56], ⟨46, true, (5903/40000)⟩⟩, ⟨.polynomial 66, [66, 10, 81, 15, 5, 69, 53], ⟨57, true, (42281/250000)⟩⟩, ⟨.polynomial 45, [26, 69, 77, 10, 85, 70, 33], ⟨45, true, (168889/500000)⟩⟩, ⟨.polynomial 18, [86, 67, 19, 83, 26, 68, 64], ⟨379, true, (220733/1000000)⟩⟩, ⟨.polynomial 78, [1, 68, 18, 84, 13, 69, 65], ⟨479, true, (83927/500000)⟩⟩]
def state66 : List Endpoint := [⟨479, true, (83927/500000)⟩, ⟨379, true, (220733/1000000)⟩, ⟨45, true, (168889/500000)⟩, ⟨57, true, (42281/250000)⟩, ⟨46, true, (5903/40000)⟩, ⟨269, true, (205513/1000000)⟩, ⟨256, true, (19871/100000)⟩, ⟨126, true, (199219/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨479, true, (83927/500000)⟩, ⟨379, true, (220733/1000000)⟩, ⟨45, true, (168889/500000)⟩, ⟨57, true, (42281/250000)⟩, ⟨46, true, (5903/40000)⟩, ⟨269, true, (205513/1000000)⟩, ⟨256, true, (19871/100000)⟩, ⟨126, true, (199219/1000000)⟩, ⟨259, true, (136733/1000000)⟩, ⟨279, true, (108607/1000000)⟩, ⟨137, true, (169687/1000000)⟩, ⟨127, true, (159087/1000000)⟩, ⟨17, true, (134869/1000000)⟩, ⟨14, true, (411673/1000000)⟩, ⟨148, true, (91883/500000)⟩, ⟨356, true, (80989/500000)⟩, ⟨346, true, (58509/500000)⟩, ⟨29, true, (140103/1000000)⟩, ⟨145, true, (39821/100000)⟩, ⟨13, true, (401717/1000000)⟩, ⟨16, true, (215717/1000000)⟩, ⟨357, true, (19493/62500)⟩, ⟨248, true, (1/5)⟩, ⟨28, true, (1/5)⟩, ⟨27, true, (118961/1000000)⟩, ⟨145, false, (278724070921/500000000000)⟩, ⟨289, false, (218787/250000)⟩, ⟨123, false, (317921244821/500000000000)⟩, ⟨235, false, (364421/500000)⟩, ⟨234, false, (278133760041/500000000000)⟩, ⟨19, false, (5894818313/13750000000)⟩, ⟨13, false, (79482753023/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221275929079/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3330748211/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 28, 34, 37, 54, 55, 56, 58, 60, 61, 62, 63, 64, 67, 69, 70, 71, 72, 73, 74, 76, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 20, [46, 4, 16], ⟨34, true, (357593/1000000)⟩⟩, ⟨.polynomial 46, [4, 13, 36], ⟨15, true, (396993/1000000)⟩⟩, ⟨.polynomial 22, [14, 46, 34], ⟨19, true, (320869/1000000)⟩⟩, ⟨.polynomial 80, [46, 44, 19], ⟨234, true, (151509/500000)⟩⟩, ⟨.polynomial 81, [47, 10, 19], ⟨235, true, (56711/125000)⟩⟩, ⟨.polynomial 77, [16, 14, 37], ⟨129, true, (180347/500000)⟩⟩, ⟨.polynomial 47, [27, 16, 41], ⟨135, true, (22983/40000)⟩⟩, ⟨.polynomial 24, [17, 8, 39], ⟨139, true, (24171/50000)⟩⟩]
def state67 : List Endpoint := [⟨139, true, (24171/50000)⟩, ⟨135, true, (22983/40000)⟩, ⟨129, true, (180347/500000)⟩, ⟨235, true, (56711/125000)⟩, ⟨234, true, (151509/500000)⟩, ⟨19, true, (320869/1000000)⟩, ⟨15, true, (396993/1000000)⟩, ⟨34, true, (357593/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 26, [44, 8, 40], ⟨149, true, (176927/500000)⟩⟩, ⟨.polynomial 27, [27], ⟨134, false, (60179/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [41, 48, 30, 56, 9, 50], ⟨346, true, (117027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [42, 49, 31, 57, 58, 4], ⟨356, true, (8099/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [42, 44, 56, 24, 60, 19, 17], ⟨267, true, (151437/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [43, 45, 57, 25, 30, 7], ⟨279, true, (27159/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [44, 46, 58, 26, 16, 32, 51], ⟨457, true, (212307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [44, 4, 56, 58, 9, 7, 6], ⟨169, true, (188477/500000)⟩⟩]
def state68 : List Endpoint := [⟨169, true, (188477/500000)⟩, ⟨457, true, (212307/1000000)⟩, ⟨279, true, (27159/250000)⟩, ⟨267, true, (151437/1000000)⟩, ⟨356, true, (8099/50000)⟩, ⟨346, true, (117027/1000000)⟩, ⟨134, false, (60179/100000)⟩, ⟨149, true, (176927/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 7,9, true⟩, [45, 5, 57, 59, 2, 17, 16], ⟨679, true, (137277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [45, 5, 23, 60, 66, 36, 15], ⟨16, true, (215957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [45, 56, 25, 61, 40, 57, 32], ⟨468, true, (4877/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [44, 54, 55, 4, 32, 17], ⟨17, true, (134911/1000000)⟩⟩]
def state69 : List Endpoint := [⟨17, true, (134911/1000000)⟩, ⟨468, true, (4877/40000)⟩, ⟨16, true, (215957/1000000)⟩, ⟨679, true, (137277/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-401717/1000000),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-396993/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-320869/1000000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-151509/500000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-56711/125000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-1/5),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-136733/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((60179/100000),[])]
def factor12 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-24171/50000),[])]
def factor13 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-91883/500000),[])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-176927/500000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-4877/40000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-188477/500000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-215957/1000000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-134911/1000000),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-220733/1000000),[])]
def factor24 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-151437/1000000),[])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-137277/1000000),[])]
def factor26 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-5903/40000),[])]
def factor29 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-8099/50000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation39
def factor39 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation42
def factor42 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation43
def terms : SignedPoly := earSupportTerms (9,7,0,2,8) true (1203409/1000000)
end CoordinateRelation43
def factor43 : Polynomial := [((-328261/1000000),[10, 13]), ((328261/1000000),[9, 10]), ((-218787/250000),[8, 13]), ((328261/1000000),[11, 12]), ((-328261/1000000),[8, 11]), ((218787/250000),[9, 12]), ((1203409/1000000),[1, 13]), ((-1203409/1000000),[1, 9])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨13, true, (401717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((401717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (396993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((396993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (320869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((320869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨234, true, (151509/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((151509/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (56711/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((56711/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (136733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((136733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (60179/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((60179/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (24171/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((24171/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (91883/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((91883/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (176927/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((176927/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (4877/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((4877/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (188477/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((188477/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (215957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((215957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨17, true, (134911/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((134911/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (220733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((220733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (151437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((151437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (137277/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((137277/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (5903/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((5903/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (8099/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((8099/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation42.terms (by simpa [CoordinateRelation42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 9 7 0 2 8 true (3049/10000) (3449/10000) (559/1250) (1203409/1000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (9,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨79, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (3449/10000) (118961/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (118961/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,8) true (559/1250) (1/5) (by decide) (by decide +kernel) (by norm_num) (hb (⟨28, true, (1/5)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    have hU := hb (⟨289, false, (218787/250000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,8,9)) ≤ (((218787/250000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (7,8,9)) :=
      Bracket.read_sound (b := (7,8,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (7,8,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((147793/500000),(75087/250000)), ((75123/500000),(157517/1000000)), ((792397/1000000),(79779/100000)), ((582491/1000000),(293759/500000)), ((792397/1000000),(79779/100000)), ((737763/1000000),(37329/50000)), ((251529/500000),(585581/1000000)), ((147629/1000000),(209243/1000000)), ((41353/200000),(163433/500000)), ((33461/50000),(390041/500000)), ((992729/1000000),1), ((113679/500000),(49593/200000)), ((430811/1000000),(2229/5000)), ((497619/500000),1)]

def box0 : Box := [((127599/1000000),(314933/1000000)), ((24973/200000),(505871/1000000)), ((3371/6250),(426847/500000)), ((212531/500000),(763221/1000000)), ((266509/500000),(426847/500000)), ((685067/1000000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((366321/500000),1), ((127569/1000000),(564127/1000000)), ((31213/250000),(31657/55000)), ((382767/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(127599/1000000)⟩, ⟨1,1,true,(24973/200000)⟩, ⟨2,0,false,(200919/500000)⟩, ⟨2,2,true,(3371/6250)⟩, ⟨2,5,true,(299081/500000)⟩, ⟨3,4,true,(266509/500000)⟩, ⟨4,0,false,(314933/1000000)⟩, ⟨4,5,true,(685067/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((127599/1000000),(314933/1000000)), ((24973/200000),(200003/500000)), ((578553/1000000),(426847/500000)), ((212531/500000),(763221/1000000)), ((70943/125000),(426847/500000)), ((685067/1000000),(872401/1000000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((154173/200000),1), ((127601/1000000),(106937/200000)), ((430811/1000000),(31657/55000)), ((382767/500000),1)]
def cutGroup1 : List Cut := [⟨4,12,true,(430811/1000000)⟩, ⟨5,11,true,(127601/1000000)⟩, ⟨6,1,false,(456669/1000000)⟩, ⟨7,1,false,(200003/500000)⟩, ⟨7,2,true,(578553/1000000)⟩, ⟨8,11,false,(106937/200000)⟩, ⟨9,4,true,(70943/125000)⟩, ⟨10,10,true,(154173/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127599/1000000),(314933/1000000)), ((24973/200000),(200003/500000)), ((578553/1000000),(426847/500000)), ((212531/500000),(293759/500000)), ((726111/1000000),(426847/500000)), ((685067/1000000),(390041/500000)), ((235959/1000000),(62239/100000)), ((127573/1000000),(522533/1000000)), ((62427/500000),(98321/200000)), ((57877/100000),(837027/1000000)), ((154173/200000),1), ((127601/1000000),(469029/1000000)), ((430811/1000000),(279197/500000)), ((476467/500000),1)]
def cutGroup2 : List Cut := [⟨11,3,false,(293759/500000)⟩, ⟨12,13,true,(394723/500000)⟩, ⟨13,11,false,(469029/1000000)⟩, ⟨14,13,true,(444633/500000)⟩, ⟨15,4,true,(726111/1000000)⟩, ⟨15,5,false,(390041/500000)⟩, ⟨15,12,false,(279197/500000)⟩, ⟨15,13,true,(476467/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127599/1000000),(314933/1000000)), ((24973/200000),(200003/500000)), ((578553/1000000),(426847/500000)), ((212531/500000),(293759/500000)), ((726111/1000000),(426847/500000)), ((685067/1000000),(390041/500000)), ((330977/1000000),(297417/500000)), ((127601/1000000),(180513/500000)), ((41353/200000),(462051/1000000)), ((57877/100000),(390041/500000)), ((154173/200000),1), ((127601/1000000),(427939/1000000)), ((430811/1000000),(279197/500000)), ((476467/500000),1)]
def cutGroup3 : List Cut := [⟨16,7,true,(127601/1000000)⟩, ⟨17,11,false,(427939/1000000)⟩, ⟨18,7,false,(180513/500000)⟩, ⟨19,6,true,(330977/1000000)⟩, ⟨20,6,false,(297417/500000)⟩, ⟨21,9,false,(390041/500000)⟩, ⟨22,8,true,(41353/200000)⟩, ⟨23,8,false,(462051/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((127599/1000000),(314933/1000000)), ((24973/200000),(123721/500000)), ((578553/1000000),(426847/500000)), ((212531/500000),(293759/500000)), ((726111/1000000),(426847/500000)), ((685067/1000000),(390041/500000)), ((332391/1000000),(297417/500000)), ((147629/1000000),(289153/1000000)), ((41353/200000),(328767/1000000)), ((33461/50000),(390041/500000)), ((154173/200000),1), ((127601/1000000),(427939/1000000)), ((430811/1000000),(279197/500000)), ((476467/500000),1)]
def cutGroup4 : List Cut := [⟨24,6,true,(332391/1000000)⟩, ⟨25,8,false,(418633/1000000)⟩, ⟨26,9,true,(33461/50000)⟩, ⟨27,7,true,(147629/1000000)⟩, ⟨28,7,false,(329501/1000000)⟩, ⟨29,7,false,(289153/1000000)⟩, ⟨30,8,false,(328767/1000000)⟩, ⟨31,1,false,(123721/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((127599/1000000),(314933/1000000)), ((24973/200000),(123721/500000)), ((726111/1000000),(79779/100000)), ((472787/1000000),(293759/500000)), ((726111/1000000),(79779/100000)), ((685067/1000000),(390041/500000)), ((251529/500000),(297417/500000)), ((147629/1000000),(209243/1000000)), ((41353/200000),(328767/1000000)), ((33461/50000),(390041/500000)), ((154173/200000),1), ((127601/1000000),(49593/200000)), ((430811/1000000),(279197/500000)), ((476467/500000),1)]
def cutGroup5 : List Cut := [⟨31,3,true,(472787/1000000)⟩, ⟨31,6,true,(251529/500000)⟩, ⟨31,7,false,(209243/1000000)⟩, ⟨32,2,true,(615117/1000000)⟩, ⟨33,2,true,(726111/1000000)⟩, ⟨34,2,false,(79779/100000)⟩, ⟨34,11,false,(49593/200000)⟩, ⟨35,4,false,(79779/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((147793/500000),(314933/1000000)), ((75123/500000),(202447/1000000)), ((182873/250000),(79779/100000)), ((472787/1000000),(293759/500000)), ((726111/1000000),(79779/100000)), ((685067/1000000),(37329/50000)), ((251529/500000),(585581/1000000)), ((147629/1000000),(209243/1000000)), ((41353/200000),(328767/1000000)), ((33461/50000),(390041/500000)), ((947799/1000000),1), ((127601/1000000),(49593/200000)), ((430811/1000000),(50249/100000)), ((476467/500000),1)]
def cutGroup6 : List Cut := [⟨36,5,false,(37329/50000)⟩, ⟨36,12,false,(50249/100000)⟩, ⟨37,1,true,(75123/500000)⟩, ⟨38,6,false,(585581/1000000)⟩, ⟨39,0,true,(147793/500000)⟩, ⟨39,1,false,(202447/1000000)⟩, ⟨39,2,true,(182873/250000)⟩, ⟨39,10,true,(947799/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((147793/500000),(75087/250000)), ((75123/500000),(157517/1000000)), ((779001/1000000),(79779/100000)), ((472787/1000000),(293759/500000)), ((792397/1000000),(79779/100000)), ((737763/1000000),(37329/50000)), ((251529/500000),(585581/1000000)), ((147629/1000000),(209243/1000000)), ((41353/200000),(328767/1000000)), ((33461/50000),(390041/500000)), ((947799/1000000),1), ((113679/500000),(49593/200000)), ((430811/1000000),(2229/5000)), ((497619/500000),1)]
def cutGroup7 : List Cut := [⟨39,11,true,(113679/500000)⟩, ⟨40,0,false,(75087/250000)⟩, ⟨40,4,true,(792397/1000000)⟩, ⟨40,5,true,(737763/1000000)⟩, ⟨40,12,false,(2229/5000)⟩, ⟨40,13,true,(497619/500000)⟩, ⟨41,1,false,(157517/1000000)⟩, ⟨41,2,true,(779001/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨41,3,true,(582491/1000000)⟩, ⟨41,10,true,(992729/1000000)⟩, ⟨42,2,true,(792397/1000000)⟩, ⟨43,8,false,(163433/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor1.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor1 (by simp [coordinateFactors])) (by decide +kernel)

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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  exact coordinate_false p hbox hs hstate69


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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppmpmm
