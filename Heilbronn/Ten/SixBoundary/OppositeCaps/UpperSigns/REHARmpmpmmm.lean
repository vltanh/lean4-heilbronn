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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmpm

/-! The scalar contradiction of the RE/HA route Rmpmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmmm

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

def facts : List SFact := [Bracket.fact (6,9,3) true, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,2,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1366177063101/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((3710910751771/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-661277999611/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((48800741/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-59380723769/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((11863224203/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2638165590239/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-36084161759/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9019217/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10770472288429/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-31148350067/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨139, false, (17023476010697/25100000000000)⟩, ⟨136, false, (1013386350526607/1575025000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (163350644150421/251000000000000)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨25, false, (16414027662493/25100000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨125, true, (87649355849579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨34, true, (8794756934291/25100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (17023476010697/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((17023476010697/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (1013386350526607/1575025000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((1013386350526607/1575025000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (5195070373/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5195070373/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (11516517/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((11516517/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (12632203/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((12632203/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (163350644150421/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((163350644150421/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (5236745409/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((5236745409/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (12038020531/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((12038020531/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (16414027662493/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((16414027662493/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (13583483/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-13583483/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (87649355849579/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-87649355849579/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (540823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-540823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (542330973337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-542330973337/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (8794756934291/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-8794756934291/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 6 0 4 5 9
def clause : Clause := [[(1,[45, 369]), (-1,[459, 36]), (-1,[59, 346]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (3,6,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 6 0 2 3 9
def clause : Clause := [[(-1,[23, 469]), (1,[239, 46]), (-1,[39, 246]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 6 3 5 7 9
def clause : Clause := [[(1,[357, 469]), (-1,[579, 346]), (-1,[379, 456]), (-1,[359, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [[(1,[136, 179]), (-1,[137, 169]), (-1,[139, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(-1,[347, 579]), (1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,0,2,3,5⟩
def clause : Clause := [[(-1,[29, 359]), (1,[39, 259]), (-1,[59, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [[(-1,[27, 347]), (1,[37, 247]), (-1,[47, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 1 2 4 7 9
def clause : Clause := [[(1,[247, 139]), (-1,[479, 123]), (-1,[279, 134]), (-1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(1,[257, 139]), (-1,[579, 123]), (-1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(1,[357]), (-1,[379]), (-1,[359]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,0,3,1,6⟩
def clause : Clause := [[(-1,[37, 167]), (1,[17, 367]), (-1,[67, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(-1,[237, 457]), (1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (-1,[137, 467]), (1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(1,[39, 579]), (-1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 5 2 3 4 1
def clause : Clause := [[(-1,[234, 15]), (-1,[134, 25]), (1,[124, 35]), (-1,[123, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 3 4 2 5 1 7
def clause : Clause := [[(1,[125, 347]), (-1,[157, 234]), (-1,[127, 345]), (-1,[257, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (1,[357, 249]), (-1,[257, 349]), (-1,[237, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,4,5,9)
def clause : Clause := [[(1,[45]), (1,[59]), (-1,[49]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(1,[247]), (-1,[279]), (-1,[249]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,6,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.2
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 33, 30], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [60, 52, 59, 55, 20], ⟨13, true, (29201/250000)⟩⟩, ⟨.polynomial 2, [61, 51, 58, 56, 17], ⟨25, true, (853/4000)⟩⟩, ⟨.polynomial 3, [62, 38, 57, 46, 20], ⟨235, true, (214511/1000000)⟩⟩, ⟨.polynomial 4, [63, 38, 2, 47, 21], ⟨123, true, (14693/125000)⟩⟩, ⟨.polynomial 5, [60, 36, 59, 38, 10], ⟨36, true, (90473/500000)⟩⟩, ⟨.polynomial 6, [49, 34, 47, 41, 10], ⟨245, true, (26433/125000)⟩⟩, ⟨.polynomial 7, [48, 40, 47, 41, 17], ⟨146, true, (87/500)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (87/500)⟩, ⟨245, true, (26433/125000)⟩, ⟨36, true, (90473/500000)⟩, ⟨123, true, (14693/125000)⟩, ⟨235, true, (214511/1000000)⟩, ⟨25, true, (853/4000)⟩, ⟨13, true, (29201/250000)⟩, ⟨146, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 35, 61, 39, 13], ⟨56, true, (145127/1000000)⟩⟩, ⟨.polynomial 9, [63, 35, 58, 44, 23], ⟨359, true, (49277/250000)⟩⟩, ⟨.polynomial 10, [42, 2, 40, 38, 14], ⟨156, true, (73373/500000)⟩⟩, ⟨.polynomial 11, [43, 32, 40, 0, 12], ⟨157, true, (99433/1000000)⟩⟩, ⟨.polynomial 12, [52, 42, 50, 45, 11], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [43, 63, 34, 67, 42, 4, 24], ⟨367, true, (17023/125000)⟩⟩, ⟨.polynomial 14, [57, 61, 48, 70, 9, 66, 21], ⟨39, true, (35991/125000)⟩⟩, ⟨.polynomial 15, [50, 62, 43, 0, 49, 64, 17], ⟨49, true, (72771/250000)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (72771/250000)⟩, ⟨39, true, (35991/125000)⟩, ⟨367, true, (17023/125000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (99433/1000000)⟩, ⟨156, true, (73373/500000)⟩, ⟨359, true, (49277/250000)⟩, ⟨56, true, (145127/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [42, 10, 65, 49, 0, 47, 30], ⟨369, true, (107323/1000000)⟩⟩, ⟨.polynomial 17, [76, 44, 71, 57, 14, 50, 26], ⟨46, true, (52403/500000)⟩⟩, ⟨.polynomial 18, [77, 40, 14, 62, 72, 54, 37], ⟨379, true, (120859/1000000)⟩⟩, ⟨.polynomial 19, [13, 1, 52], ⟨34, true, (5918/15625)⟩⟩, ⟨.polynomial 20, [70, 68, 8], ⟨15, true, (285433/1000000)⟩⟩, ⟨.polynomial 21, [8, 61, 54], ⟨234, true, (288863/1000000)⟩⟩, ⟨.polynomial 22, [55, 5, 46], ⟨349, true, (293323/1000000)⟩⟩, ⟨.polynomial 23, [52, 9, 44], ⟨136, true, (40273/125000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (40273/125000)⟩, ⟨349, true, (293323/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨15, true, (285433/1000000)⟩, ⟨34, true, (5918/15625)⟩, ⟨379, true, (120859/1000000)⟩, ⟨46, true, (52403/500000)⟩, ⟨369, true, (107323/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [53, 5, 44], ⟨139, true, (306859/1000000)⟩⟩, ⟨.polynomial 25, [1, 25], ⟨369, true, (108583/1000000)⟩⟩, ⟨.polynomial 26, [4], ⟨123, true, (288863/1000000)⟩⟩, ⟨.polynomial 27, [6], ⟨13, true, (285433/1000000)⟩⟩, ⟨.polynomial 28, [62], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 29, [64], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [48, 66, 74, 87, 84, 26, 20], ⟨357, true, (33393/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [49, 67, 75, 88, 84, 24, 57], ⟨457, true, (6573/50000)⟩⟩]
def state3 : List Endpoint := [⟨457, true, (6573/50000)⟩, ⟨357, true, (33393/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (285433/1000000)⟩, ⟨123, true, (288863/1000000)⟩, ⟨369, true, (108583/1000000)⟩, ⟨139, true, (306859/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [49, 65, 14, 26, 48, 45], ⟨16, false, (10257/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [50, 66, 15, 27, 82, 23, 59], ⟨569, true, (127137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [46, 59, 79, 16, 93, 12, 76], ⟨236, true, (11719/100000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [2, 56, 81, 83, 84, 58, 1], ⟨579, true, (124187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [46, 69, 76, 1, 33, 90, 89], ⟨56, true, (46239/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [47, 70, 77, 2, 10, 41], ⟨136, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 71, 78, 3, 77, 70, 66], ⟨156, true, (214163/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [45, 59, 75, 76, 17, 73, 16], ⟨347, true, (45569/125000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (45569/125000)⟩, ⟨156, true, (214163/1000000)⟩, ⟨136, false, (23551/40000)⟩, ⟨56, true, (46239/200000)⟩, ⟨579, true, (124187/1000000)⟩, ⟨236, true, (11719/100000)⟩, ⟨569, true, (127137/1000000)⟩, ⟨16, false, (10257/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, true, (45569/125000)⟩, ⟨156, true, (214163/1000000)⟩, ⟨136, false, (23551/40000)⟩, ⟨56, true, (46239/200000)⟩, ⟨579, true, (124187/1000000)⟩, ⟨236, true, (11719/100000)⟩, ⟨457, true, (6573/50000)⟩, ⟨357, true, (33393/125000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (285433/1000000)⟩, ⟨123, true, (288863/1000000)⟩, ⟨369, true, (108583/1000000)⟩, ⟨139, true, (306859/1000000)⟩, ⟨136, true, (40273/125000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨34, true, (5918/15625)⟩, ⟨379, true, (120859/1000000)⟩, ⟨46, true, (52403/500000)⟩, ⟨157, true, (99433/1000000)⟩, ⟨146, true, (87/500)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 28, 32, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 57, 58, 60, 61, 63, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 80, 81, 84, 87, 88, 90, 94, 96, 98, 99] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [25, 35, 47, 48, 5, 14, 12], ⟨367, true, (37411/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [25, 40, 43, 45, 17, 56], ⟨36, true, (37339/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [25, 22, 16, 46, 17, 13], ⟨236, true, (13683/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [11, 22, 44, 10, 58, 13], ⟨37, true, (5491/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 40, 3, 45, 49, 24], ⟨147, true, (27421/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 41, 4, 46, 48, 6], ⟨157, true, (119309/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [27, 41, 23, 47, 64, 63, 62], ⟨27, true, (14813/125000)⟩⟩, ⟨.polynomial 30, [0, 58, 54], ⟨29, true, (38063/125000)⟩⟩]
def state5 : List Endpoint := [⟨29, true, (38063/125000)⟩, ⟨27, true, (14813/125000)⟩, ⟨157, true, (119309/1000000)⟩, ⟨147, true, (27421/200000)⟩, ⟨37, true, (5491/31250)⟩, ⟨236, true, (13683/100000)⟩, ⟨36, true, (37339/200000)⟩, ⟨367, true, (37411/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [6, 26, 52], ⟨34, true, (384501/1000000)⟩⟩, ⟨.polynomial 32, [63, 62, 3], ⟨15, true, (305309/1000000)⟩⟩, ⟨.polynomial 33, [64, 61, 14], ⟨59, true, (310187/1000000)⟩⟩, ⟨.polynomial 34, [8, 60, 55], ⟨234, true, (32283/100000)⟩⟩, ⟨.polynomial 35, [53, 11, 48], ⟨136, true, (83911/250000)⟩⟩, ⟨.polynomial 2, [71, 2, 5, 68, 45], ⟨25, true, (11669/50000)⟩⟩, ⟨.polynomial 5, [5, 56, 69, 58, 38], ⟨36, true, (9393/50000)⟩⟩, ⟨.polynomial 36, [3, 58, 26, 61, 38], ⟨235, true, (145637/500000)⟩⟩]
def state6 : List Endpoint := [⟨235, true, (145637/500000)⟩, ⟨36, true, (9393/50000)⟩, ⟨25, true, (11669/50000)⟩, ⟨136, true, (83911/250000)⟩, ⟨234, true, (32283/100000)⟩, ⟨59, true, (310187/1000000)⟩, ⟨15, true, (305309/1000000)⟩, ⟨34, true, (384501/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [4, 3, 27, 60, 39], ⟨236, true, (154273/1000000)⟩⟩, ⟨.polynomial 38, [5, 58, 28, 17, 40], ⟨237, true, (154397/1000000)⟩⟩, ⟨.polynomial 6, [6, 58, 68, 64, 41], ⟨245, true, (217641/1000000)⟩⟩, ⟨.polynomial 39, [74, 59, 9, 65, 27], ⟨45, true, (211043/1000000)⟩⟩, ⟨.polynomial 40, [66, 57, 63, 58, 29], ⟨359, true, (62317/250000)⟩⟩, ⟨.polynomial 41, [32, 16, 71, 62, 44], ⟨127, true, (12821/125000)⟩⟩, ⟨.polynomial 42, [67, 59, 35, 62, 30], ⟨149, true, (142081/1000000)⟩⟩, ⟨.polynomial 13, [10, 77, 59, 78, 64, 26, 53], ⟨367, true, (78147/500000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (78147/500000)⟩, ⟨149, true, (142081/1000000)⟩, ⟨127, true, (12821/125000)⟩, ⟨359, true, (62317/250000)⟩, ⟨45, true, (211043/1000000)⟩, ⟨245, true, (217641/1000000)⟩, ⟨237, true, (154397/1000000)⟩, ⟨236, true, (154273/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [79, 71, 3, 17, 13, 6, 56], ⟨257, true, (19229/125000)⟩⟩, ⟨.polynomial 44, [72, 35, 76, 36, 17, 66, 46], ⟨27, true, (120503/1000000)⟩⟩, ⟨.polynomial 45, [6, 67, 32, 36, 80, 71, 34], ⟨47, true, (84391/500000)⟩⟩, ⟨.polynomial 46, [64, 71, 4, 69, 65, 14, 36], ⟨369, true, (34691/200000)⟩⟩, ⟨.polynomial 17, [86, 67, 83, 77, 14, 72, 56], ⟨46, true, (26823/250000)⟩⟩, ⟨.polynomial 47, [66, 73, 42, 68, 8, 49, 37], ⟨469, true, (111733/1000000)⟩⟩, ⟨.polynomial 48, [67, 30, 43, 36, 9, 25, 38], ⟨479, true, (37593/250000)⟩⟩, ⟨.polynomial 49, [19, 66, 76, 78, 42, 0, 57], ⟨379, true, (157447/1000000)⟩⟩]
def state8 : List Endpoint := [⟨379, true, (157447/1000000)⟩, ⟨479, true, (37593/250000)⟩, ⟨469, true, (111733/1000000)⟩, ⟨46, true, (26823/250000)⟩, ⟨369, true, (34691/200000)⟩, ⟨47, true, (84391/500000)⟩, ⟨27, true, (120503/1000000)⟩, ⟨257, true, (19229/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [78, 67, 72, 0, 77, 36, 40], ⟨479, true, (91247/500000)⟩⟩, ⟨.polynomial 51, [7, 84, 80], ⟨29, true, (306503/1000000)⟩⟩, ⟨.polynomial 19, [19, 5, 78], ⟨34, true, (48519/125000)⟩⟩, ⟨.polynomial 52, [8, 88, 30], ⟨14, true, (398887/1000000)⟩⟩, ⟨.polynomial 53, [9, 87, 3], ⟨49, true, (111069/250000)⟩⟩, ⟨.polynomial 21, [20, 86, 81], ⟨234, true, (340273/1000000)⟩⟩, ⟨.polynomial 54, [13, 16, 32], ⟨125, true, (375709/1000000)⟩⟩, ⟨.polynomial 22, [83, 11, 9], ⟨349, true, (94547/250000)⟩⟩]
def state9 : List Endpoint := [⟨349, true, (94547/250000)⟩, ⟨125, true, (375709/1000000)⟩, ⟨234, true, (340273/1000000)⟩, ⟨49, true, (111069/250000)⟩, ⟨14, true, (398887/1000000)⟩, ⟨34, true, (48519/125000)⟩, ⟨29, true, (306503/1000000)⟩, ⟨479, true, (91247/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨349, true, (94547/250000)⟩, ⟨125, true, (375709/1000000)⟩, ⟨234, true, (340273/1000000)⟩, ⟨49, true, (111069/250000)⟩, ⟨14, true, (398887/1000000)⟩, ⟨34, true, (48519/125000)⟩, ⟨29, true, (306503/1000000)⟩, ⟨479, true, (91247/500000)⟩, ⟨379, true, (157447/1000000)⟩, ⟨469, true, (111733/1000000)⟩, ⟨46, true, (26823/250000)⟩, ⟨369, true, (34691/200000)⟩, ⟨47, true, (84391/500000)⟩, ⟨27, true, (120503/1000000)⟩, ⟨257, true, (19229/125000)⟩, ⟨367, true, (78147/500000)⟩, ⟨149, true, (142081/1000000)⟩, ⟨127, true, (12821/125000)⟩, ⟨359, true, (62317/250000)⟩, ⟨45, true, (211043/1000000)⟩, ⟨245, true, (217641/1000000)⟩, ⟨236, true, (154273/1000000)⟩, ⟨235, true, (145637/500000)⟩, ⟨36, true, (9393/50000)⟩, ⟨25, true, (11669/50000)⟩, ⟨59, true, (310187/1000000)⟩, ⟨15, true, (305309/1000000)⟩, ⟨147, true, (27421/200000)⟩, ⟨37, true, (5491/31250)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (87/500)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 35, 36, 48, 49, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [50, 15, 45], ⟨136, true, (171147/500000)⟩⟩, ⟨.polynomial 24, [51, 9, 45], ⟨139, true, (343447/1000000)⟩⟩, ⟨.polynomial 26, [4], ⟨123, true, (340273/1000000)⟩⟩, ⟨.polynomial 27, [29], ⟨13, true, (305309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [47, 60, 63, 17, 67, 26, 22], ⟨357, true, (156991/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [48, 61, 64, 18, 24, 25, 52], ⟨457, true, (139871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [48, 59, 16, 29, 31, 24, 53], ⟨569, true, (137733/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 34, 68, 19, 32, 54, 53], ⟨579, true, (26509/200000)⟩⟩]
def state10 : List Endpoint := [⟨579, true, (26509/200000)⟩, ⟨569, true, (137733/1000000)⟩, ⟨457, true, (139871/1000000)⟩, ⟨357, true, (156991/500000)⟩, ⟨13, true, (305309/1000000)⟩, ⟨123, true, (340273/1000000)⟩, ⟨139, true, (343447/1000000)⟩, ⟨136, true, (171147/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 61, 65, 29, 32, 71, 27], ⟨56, true, (32609/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 62, 66, 30, 22, 37, 21], ⟨67, true, (139567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [49, 63, 67, 31, 7, 44], ⟨136, false, (58153/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 64, 68, 32, 12, 63, 60], ⟨156, true, (108949/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 65, 69, 33, 26, 7, 6], ⟨567, true, (41593/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [49, 57, 69, 30, 15, 67, 13], ⟨347, true, (82673/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [50, 58, 70, 31, 35, 13, 25], ⟨367, true, (96463/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [50, 63, 66, 68, 20, 78], ⟨36, true, (943/5000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (943/5000)⟩, ⟨367, true, (96463/500000)⟩, ⟨347, true, (82673/200000)⟩, ⟨567, true, (41593/250000)⟩, ⟨156, true, (108949/500000)⟩, ⟨136, false, (58153/100000)⟩, ⟨67, true, (139567/1000000)⟩, ⟨56, true, (32609/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [51, 64, 67, 69, 12, 20, 42], ⟨16, true, (81069/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [52, 65, 68, 70, 14, 75, 18], ⟨126, true, (77621/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [52, 49, 17, 71, 20, 15], ⟨236, true, (16899/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 64, 4, 69, 15, 2], ⟨17, true, (20137/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 65, 5, 70, 17, 2], ⟨127, true, (29121/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 66, 6, 71, 75, 52], ⟨147, true, (138813/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 67, 7, 72, 74, 10], ⟨157, true, (121393/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [55, 67, 31, 73, 88, 87, 29], ⟨27, true, (30569/250000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (30569/250000)⟩, ⟨157, true, (121393/1000000)⟩, ⟨147, true, (138813/1000000)⟩, ⟨127, true, (29121/250000)⟩, ⟨17, true, (20137/200000)⟩, ⟨236, true, (16899/100000)⟩, ⟨126, true, (77621/200000)⟩, ⟨16, true, (81069/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [0, 83, 80], ⟨29, true, (77069/250000)⟩⟩, ⟨.polynomial 31, [9, 35, 78], ⟨34, true, (97223/250000)⟩⟩, ⟨.polynomial 32, [88, 6, 3], ⟨15, true, (157539/500000)⟩⟩, ⟨.polynomial 33, [89, 86, 19], ⟨59, true, (63709/200000)⟩⟩, ⟨.polynomial 55, [8, 18, 73], ⟨16, true, (83313/250000)⟩⟩, ⟨.polynomial 34, [10, 86, 82], ⟨234, true, (35499/100000)⟩⟩, ⟨.polynomial 35, [80, 15, 75], ⟨136, true, (189463/500000)⟩⟩, ⟨.polynomial 2, [96, 3, 6, 94, 72], ⟨25, true, (29597/125000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (29597/125000)⟩, ⟨136, true, (189463/500000)⟩, ⟨234, true, (35499/100000)⟩, ⟨16, true, (83313/250000)⟩, ⟨59, true, (63709/200000)⟩, ⟨15, true, (157539/500000)⟩, ⟨34, true, (97223/250000)⟩, ⟨29, true, (77069/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨25, true, (29597/125000)⟩, ⟨136, true, (189463/500000)⟩, ⟨234, true, (35499/100000)⟩, ⟨16, true, (83313/250000)⟩, ⟨59, true, (63709/200000)⟩, ⟨15, true, (157539/500000)⟩, ⟨34, true, (97223/250000)⟩, ⟨29, true, (77069/250000)⟩, ⟨27, true, (30569/250000)⟩, ⟨157, true, (121393/1000000)⟩, ⟨147, true, (138813/1000000)⟩, ⟨127, true, (29121/250000)⟩, ⟨126, true, (77621/200000)⟩, ⟨347, true, (82673/200000)⟩, ⟨567, true, (41593/250000)⟩, ⟨136, false, (58153/100000)⟩, ⟨56, true, (32609/125000)⟩, ⟨579, true, (26509/200000)⟩, ⟨569, true, (137733/1000000)⟩, ⟨457, true, (139871/1000000)⟩, ⟨13, true, (305309/1000000)⟩, ⟨123, true, (340273/1000000)⟩, ⟨139, true, (343447/1000000)⟩, ⟨49, true, (111069/250000)⟩, ⟨479, true, (91247/500000)⟩, ⟨469, true, (111733/1000000)⟩, ⟨47, true, (84391/500000)⟩, ⟨149, true, (142081/1000000)⟩, ⟨359, true, (62317/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (87/500)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 18, 19, 21, 23, 24, 25, 26, 28, 29, 30, 35, 39, 41, 44, 48, 50, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 56, [6, 1, 20, 53, 34], ⟨36, true, (5013/25000)⟩⟩, ⟨.polynomial 37, [3, 2, 22, 54, 35], ⟨236, true, (189573/1000000)⟩⟩, ⟨.polynomial 38, [4, 52, 23, 15, 36], ⟨237, true, (99071/500000)⟩⟩, ⟨.polynomial 6, [5, 52, 61, 58, 37], ⟨245, true, (55543/250000)⟩⟩, ⟨.polynomial 57, [59, 31, 58, 51, 37], ⟨145, true, (126343/1000000)⟩⟩, ⟨.polynomial 39, [67, 0, 10, 60, 34], ⟨45, true, (216957/1000000)⟩⟩, ⟨.polynomial 58, [26, 51, 9, 56, 21], ⟨17, true, (2553/25000)⟩⟩, ⟨.polynomial 42, [61, 53, 29, 2, 36], ⟨149, true, (1497/10000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (1497/10000)⟩, ⟨17, true, (2553/25000)⟩, ⟨45, true, (216957/1000000)⟩, ⟨145, true, (126343/1000000)⟩, ⟨245, true, (55543/250000)⟩, ⟨237, true, (99071/500000)⟩, ⟨236, true, (189573/1000000)⟩, ⟨36, true, (5013/25000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 59, [10, 1, 62, 16, 29, 34, 45], ⟨37, true, (203701/1000000)⟩⟩, ⟨.polynomial 14, [11, 69, 63, 16, 30, 32, 46], ⟨39, true, (454233/1000000)⟩⟩, ⟨.polynomial 60, [65, 22, 5, 8, 62, 67, 44], ⟨256, true, (104143/500000)⟩⟩, ⟨.polynomial 43, [73, 67, 39, 19, 15, 8, 52], ⟨257, true, (1083/6250)⟩⟩, ⟨.polynomial 44, [68, 32, 71, 33, 19, 62, 44], ⟨27, true, (26159/200000)⟩⟩, ⟨.polynomial 45, [7, 63, 32, 33, 74, 67, 42], ⟨47, true, (17673/100000)⟩⟩, ⟨.polynomial 61, [30, 64, 28, 34, 75, 15, 43], ⟨67, true, (9561/62500)⟩⟩, ⟨.polynomial 62, [4, 65, 29, 36, 3, 16, 44], ⟨267, true, (196453/1000000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (196453/1000000)⟩, ⟨67, true, (9561/62500)⟩, ⟨47, true, (17673/100000)⟩, ⟨27, true, (26159/200000)⟩, ⟨257, true, (1083/6250)⟩, ⟨256, true, (104143/500000)⟩, ⟨39, true, (454233/1000000)⟩, ⟨37, true, (203701/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [62, 69, 8, 67, 63, 17, 46], ⟨369, true, (7557/40000)⟩⟩, ⟨.polynomial 63, [81, 42, 7, 74, 24, 70, 55], ⟨46, true, (4319/40000)⟩⟩, ⟨.polynomial 47, [64, 71, 40, 66, 46, 49, 47], ⟨469, true, (29113/250000)⟩⟩, ⟨.polynomial 49, [21, 63, 73, 75, 40, 43, 56], ⟨379, true, (3643/20000)⟩⟩, ⟨.polynomial 50, [75, 64, 15, 0, 74, 37, 49], ⟨479, true, (195487/1000000)⟩⟩, ⟨.polynomial 51, [8, 80, 77], ⟨29, true, (63359/200000)⟩⟩, ⟨.polynomial 19, [21, 4, 75], ⟨34, true, (80299/200000)⟩⟩, ⟨.polynomial 53, [9, 82, 2], ⟨49, true, (465217/1000000)⟩⟩]
def state16 : List Endpoint := [⟨49, true, (465217/1000000)⟩, ⟨34, true, (80299/200000)⟩, ⟨29, true, (63359/200000)⟩, ⟨479, true, (195487/1000000)⟩, ⟨379, true, (3643/20000)⟩, ⟨469, true, (29113/250000)⟩, ⟨46, true, (4319/40000)⟩, ⟨369, true, (7557/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [85, 17, 33], ⟨15, true, (316513/1000000)⟩⟩, ⟨.polynomial 64, [18, 10, 70], ⟨16, true, (5439/15625)⟩⟩, ⟨.polynomial 21, [24, 83, 79], ⟨234, true, (375573/1000000)⟩⟩, ⟨.polynomial 54, [15, 38, 36], ⟨125, true, (411157/1000000)⟩⟩, ⟨.polynomial 22, [81, 11, 9], ⟨349, true, (398377/1000000)⟩⟩, ⟨.polynomial 24, [79, 9, 73], ⟨139, true, (7363/20000)⟩⟩, ⟨.polynomial 26, [3], ⟨123, true, (375573/1000000)⟩⟩, ⟨.polynomial 27, [6], ⟨13, true, (316513/1000000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (316513/1000000)⟩, ⟨123, true, (375573/1000000)⟩, ⟨139, true, (7363/20000)⟩, ⟨349, true, (398377/1000000)⟩, ⟨125, true, (411157/1000000)⟩, ⟨234, true, (375573/1000000)⟩, ⟨16, true, (5439/15625)⟩, ⟨15, true, (316513/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [27], ⟨134, false, (873657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [76, 89, 92, 20, 27, 29, 80], ⟨457, true, (2217/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [77, 90, 93, 21, 50, 23, 52], ⟨567, true, (87571/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [77, 88, 17, 34, 39, 63, 82], ⟨569, true, (138803/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [76, 46, 29, 22, 40, 83, 82], ⟨579, true, (134579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 90, 94, 35, 37, 99, 31], ⟨56, true, (132799/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [77, 91, 95, 36, 25, 29, 24], ⟨67, true, (77131/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [78, 92, 96, 37, 8, 6], ⟨136, false, (574519/1000000)⟩⟩]
def state18 : List Endpoint := [⟨136, false, (574519/1000000)⟩, ⟨67, true, (77131/500000)⟩, ⟨56, true, (132799/500000)⟩, ⟨579, true, (134579/1000000)⟩, ⟨569, true, (138803/1000000)⟩, ⟨567, true, (87571/500000)⟩, ⟨457, true, (2217/15625)⟩, ⟨134, false, (873657/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨136, false, (574519/1000000)⟩, ⟨67, true, (77131/500000)⟩, ⟨56, true, (132799/500000)⟩, ⟨579, true, (134579/1000000)⟩, ⟨569, true, (138803/1000000)⟩, ⟨567, true, (87571/500000)⟩, ⟨457, true, (2217/15625)⟩, ⟨134, false, (873657/1000000)⟩, ⟨13, true, (316513/1000000)⟩, ⟨123, true, (375573/1000000)⟩, ⟨139, true, (7363/20000)⟩, ⟨349, true, (398377/1000000)⟩, ⟨125, true, (411157/1000000)⟩, ⟨234, true, (375573/1000000)⟩, ⟨16, true, (5439/15625)⟩, ⟨49, true, (465217/1000000)⟩, ⟨34, true, (80299/200000)⟩, ⟨29, true, (63359/200000)⟩, ⟨479, true, (195487/1000000)⟩, ⟨379, true, (3643/20000)⟩, ⟨469, true, (29113/250000)⟩, ⟨46, true, (4319/40000)⟩, ⟨369, true, (7557/40000)⟩, ⟨267, true, (196453/1000000)⟩, ⟨47, true, (17673/100000)⟩, ⟨27, true, (26159/200000)⟩, ⟨257, true, (1083/6250)⟩, ⟨149, true, (1497/10000)⟩, ⟨145, true, (126343/1000000)⟩, ⟨236, true, (189573/1000000)⟩, ⟨136, true, (189463/500000)⟩, ⟨127, true, (29121/250000)⟩, ⟨359, true, (62317/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (87/500)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 32, 35, 38, 41, 51, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [42, 55, 59, 29, 12, 54, 28], ⟨156, true, (22493/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [40, 48, 59, 32, 14, 57, 12], ⟨347, true, (439693/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [41, 49, 60, 33, 31, 32, 24], ⟨367, true, (112077/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [42, 50, 61, 34, 62, 38, 23], ⟨467, true, (22679/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [42, 55, 57, 59, 13, 64, 16], ⟨126, true, (10407/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [12, 40, 35, 60, 21, 13], ⟨36, true, (20783/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [13, 41, 36, 61, 19, 15], ⟨236, true, (101437/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 55, 4, 59, 15, 21], ⟨17, true, (107583/1000000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (107583/1000000)⟩, ⟨236, true, (101437/500000)⟩, ⟨36, true, (20783/100000)⟩, ⟨126, true, (10407/25000)⟩, ⟨467, true, (22679/200000)⟩, ⟨367, true, (112077/500000)⟩, ⟨347, true, (439693/1000000)⟩, ⟨156, true, (22493/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 56, 5, 60, 17, 3], ⟨127, true, (6409/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [9, 57, 6, 61, 42, 62], ⟨357, false, (472523/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 58, 7, 62, 66, 45], ⟨147, true, (140507/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 59, 8, 63, 65, 10], ⟨157, true, (31003/250000)⟩⟩, ⟨.polynomial 31, [6, 33, 67], ⟨34, true, (81761/200000)⟩⟩, ⟨.polynomial 32, [76, 5, 1], ⟨15, true, (64919/200000)⟩⟩, ⟨.polynomial 33, [77, 75, 17], ⟨59, true, (320579/1000000)⟩⟩, ⟨.polynomial 55, [7, 16, 63], ⟨16, true, (70969/200000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (70969/200000)⟩, ⟨59, true, (320579/1000000)⟩, ⟨15, true, (64919/200000)⟩, ⟨34, true, (81761/200000)⟩, ⟨157, true, (31003/250000)⟩, ⟨147, true, (140507/1000000)⟩, ⟨357, false, (472523/1000000)⟩, ⟨127, true, (6409/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [9, 75, 71], ⟨234, true, (194437/500000)⟩⟩, ⟨.polynomial 65, [43, 8, 5], ⟨125, true, (6648/15625)⟩⟩, ⟨.polynomial 66, [9, 41, 66], ⟨126, true, (417633/1000000)⟩⟩, ⟨.polynomial 35, [71, 16, 67], ⟨136, true, (205077/500000)⟩⟩, ⟨.polynomial 2, [86, 5, 37, 84, 64], ⟨25, true, (121281/500000)⟩⟩, ⟨.polynomial 56, [8, 1, 29, 76, 28], ⟨36, true, (225613/1000000)⟩⟩, ⟨.polynomial 36, [5, 76, 31, 79, 29], ⟨235, true, (18041/50000)⟩⟩, ⟨.polynomial 37, [6, 3, 32, 78, 30], ⟨236, true, (222543/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (222543/1000000)⟩, ⟨235, true, (18041/50000)⟩, ⟨36, true, (225613/1000000)⟩, ⟨25, true, (121281/500000)⟩, ⟨136, true, (205077/500000)⟩, ⟨126, true, (417633/1000000)⟩, ⟨125, true, (6648/15625)⟩, ⟨234, true, (194437/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [7, 76, 33, 22, 31], ⟨237, true, (230413/1000000)⟩⟩, ⟨.polynomial 57, [82, 52, 81, 75, 62], ⟨145, true, (3223/25000)⟩⟩, ⟨.polynomial 39, [90, 0, 12, 83, 59], ⟨45, true, (111289/500000)⟩⟩, ⟨.polynomial 67, [4, 1, 9, 84, 60], ⟨245, true, (114579/500000)⟩⟩, ⟨.polynomial 58, [36, 76, 12, 80, 28], ⟨17, true, (4347/40000)⟩⟩, ⟨.polynomial 68, [38, 77, 10, 81, 29], ⟨127, true, (128399/1000000)⟩⟩, ⟨.polynomial 42, [86, 79, 40, 4, 63], ⟨149, true, (31069/200000)⟩⟩, ⟨.polynomial 59, [14, 2, 87, 56, 40, 55, 71], ⟨37, true, (45501/200000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (45501/200000)⟩, ⟨149, true, (31069/200000)⟩, ⟨127, true, (128399/1000000)⟩, ⟨17, true, (4347/40000)⟩, ⟨245, true, (114579/500000)⟩, ⟨45, true, (111289/500000)⟩, ⟨145, true, (3223/25000)⟩, ⟨237, true, (230413/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨37, true, (45501/200000)⟩, ⟨149, true, (31069/200000)⟩, ⟨127, true, (128399/1000000)⟩, ⟨17, true, (4347/40000)⟩, ⟨245, true, (114579/500000)⟩, ⟨45, true, (111289/500000)⟩, ⟨145, true, (3223/25000)⟩, ⟨237, true, (230413/1000000)⟩, ⟨236, true, (222543/1000000)⟩, ⟨235, true, (18041/50000)⟩, ⟨36, true, (225613/1000000)⟩, ⟨25, true, (121281/500000)⟩, ⟨136, true, (205077/500000)⟩, ⟨126, true, (417633/1000000)⟩, ⟨234, true, (194437/500000)⟩, ⟨59, true, (320579/1000000)⟩, ⟨157, true, (31003/250000)⟩, ⟨147, true, (140507/1000000)⟩, ⟨357, false, (472523/1000000)⟩, ⟨467, true, (22679/200000)⟩, ⟨56, true, (132799/500000)⟩, ⟨579, true, (134579/1000000)⟩, ⟨569, true, (138803/1000000)⟩, ⟨567, true, (87571/500000)⟩, ⟨457, true, (2217/15625)⟩, ⟨134, false, (873657/1000000)⟩, ⟨13, true, (316513/1000000)⟩, ⟨123, true, (375573/1000000)⟩, ⟨49, true, (465217/1000000)⟩, ⟨29, true, (63359/200000)⟩, ⟨479, true, (195487/1000000)⟩, ⟨379, true, (3643/20000)⟩, ⟨469, true, (29113/250000)⟩, ⟨27, true, (26159/200000)⟩, ⟨359, true, (62317/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 21, 22, 28, 34, 35, 36, 37, 38, 39, 40, 41, 47, 49, 50, 51, 52, 57, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 14, [14, 61, 56, 29, 27, 28, 40], ⟨39, true, (491439/1000000)⟩⟩, ⟨.polynomial 60, [58, 14, 7, 9, 55, 60, 26], ⟨256, true, (27977/125000)⟩⟩, ⟨.polynomial 43, [65, 60, 36, 35, 17, 9, 46], ⟨257, true, (37753/200000)⟩⟩, ⟨.polynomial 44, [61, 29, 63, 30, 32, 55, 40], ⟨27, true, (6917/50000)⟩⟩, ⟨.polynomial 45, [9, 56, 28, 30, 66, 60, 39], ⟨47, true, (90257/500000)⟩⟩, ⟨.polynomial 61, [25, 57, 28, 31, 67, 17, 40], ⟨67, true, (164049/1000000)⟩⟩, ⟨.polynomial 69, [10, 58, 30, 33, 3, 62, 41], ⟨247, true, (71291/250000)⟩⟩, ⟨.polynomial 62, [5, 59, 30, 34, 4, 19, 42], ⟨267, true, (56871/250000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (56871/250000)⟩, ⟨247, true, (71291/250000)⟩, ⟨67, true, (164049/1000000)⟩, ⟨47, true, (90257/500000)⟩, ⟨27, true, (6917/50000)⟩, ⟨257, true, (37753/200000)⟩, ⟨256, true, (27977/125000)⟩, ⟨39, true, (491439/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 46, [57, 63, 9, 61, 58, 20, 44], ⟨369, true, (50033/250000)⟩⟩, ⟨.polynomial 63, [74, 41, 8, 68, 38, 64, 50], ⟨46, true, (57103/500000)⟩⟩, ⟨.polynomial 70, [31, 65, 41, 61, 44, 29, 28], ⟨469, true, (30539/250000)⟩⟩, ⟨.polynomial 49, [25, 58, 67, 69, 38, 41, 51], ⟨379, true, (99331/500000)⟩⟩, ⟨.polynomial 50, [69, 59, 18, 0, 68, 33, 47], ⟨479, true, (201049/1000000)⟩⟩, ⟨.polynomial 51, [9, 73, 71], ⟨29, true, (16217/50000)⟩⟩, ⟨.polynomial 19, [24, 4, 69], ⟨34, true, (432819/1000000)⟩⟩, ⟨.polynomial 53, [10, 75, 2], ⟨49, true, (474563/1000000)⟩⟩]
def state24 : List Endpoint := [⟨49, true, (474563/1000000)⟩, ⟨34, true, (432819/1000000)⟩, ⟨29, true, (16217/50000)⟩, ⟨479, true, (201049/1000000)⟩, ⟨379, true, (99331/500000)⟩, ⟨469, true, (30539/250000)⟩, ⟨46, true, (57103/500000)⟩, ⟨369, true, (50033/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 20, [78, 19, 32], ⟨15, true, (325687/1000000)⟩⟩, ⟨.polynomial 64, [20, 11, 65], ⟨16, true, (91431/250000)⟩⟩, ⟨.polynomial 21, [26, 77, 73], ⟨234, true, (408543/1000000)⟩⟩, ⟨.polynomial 71, [12, 21, 36], ⟨124, true, (55407/100000)⟩⟩, ⟨.polynomial 54, [17, 22, 36], ⟨125, true, (55147/125000)⟩⟩, ⟨.polynomial 72, [23, 13, 69], ⟨126, true, (448883/1000000)⟩⟩, ⟨.polynomial 73, [24, 80, 69], ⟨129, true, (314399/1000000)⟩⟩, ⟨.polynomial 22, [78, 14, 12], ⟨349, true, (51911/125000)⟩⟩]
def state25 : List Endpoint := [⟨349, true, (51911/125000)⟩, ⟨129, true, (314399/1000000)⟩, ⟨126, true, (448883/1000000)⟩, ⟨125, true, (55147/125000)⟩, ⟨124, true, (55407/100000)⟩, ⟨234, true, (408543/1000000)⟩, ⟨16, true, (91431/250000)⟩, ⟨15, true, (325687/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [76, 12, 71], ⟨139, true, (192331/500000)⟩⟩, ⟨.polynomial 26, [6], ⟨123, true, (408543/1000000)⟩⟩, ⟨.polynomial 27, [9], ⟨13, true, (325687/1000000)⟩⟩, ⟨.polynomial 28, [33], ⟨134, false, (21777/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [74, 86, 88, 24, 91, 37, 62], ⟨357, true, (163707/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [75, 87, 89, 25, 49, 27, 51], ⟨567, true, (179711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [75, 85, 20, 40, 45, 64, 80], ⟨569, true, (14021/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [75, 19, 91, 31, 36, 88, 81], ⟨457, true, (144779/1000000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (144779/1000000)⟩, ⟨569, true, (14021/100000)⟩, ⟨567, true, (179711/1000000)⟩, ⟨357, true, (163707/500000)⟩, ⟨134, false, (21777/25000)⟩, ⟨13, true, (325687/1000000)⟩, ⟨123, true, (408543/1000000)⟩, ⟨139, true, (192331/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 49, 35, 27, 47, 82, 81], ⟨579, true, (67733/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [75, 88, 92, 41, 44, 96, 38], ⟨56, true, (5409/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [76, 89, 93, 42, 30, 34, 29], ⟨67, true, (1321/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [77, 90, 94, 43, 9, 7], ⟨136, false, (284011/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [78, 91, 95, 44, 16, 92], ⟨146, true, (175867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [79, 92, 96, 45, 16, 91, 43], ⟨156, true, (231011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [80, 93, 97, 46, 15, 13, 39], ⟨169, true, (21007/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [78, 86, 97, 41, 20, 95, 15], ⟨347, true, (463013/1000000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (463013/1000000)⟩, ⟨169, true, (21007/100000)⟩, ⟨156, true, (231011/1000000)⟩, ⟨146, true, (175867/1000000)⟩, ⟨136, false, (284011/500000)⟩, ⟨67, true, (1321/8000)⟩, ⟨56, true, (5409/20000)⟩, ⟨579, true, (67733/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨347, true, (463013/1000000)⟩, ⟨169, true, (21007/100000)⟩, ⟨156, true, (231011/1000000)⟩, ⟨146, true, (175867/1000000)⟩, ⟨136, false, (284011/500000)⟩, ⟨67, true, (1321/8000)⟩, ⟨56, true, (5409/20000)⟩, ⟨579, true, (67733/500000)⟩, ⟨457, true, (144779/1000000)⟩, ⟨569, true, (14021/100000)⟩, ⟨567, true, (179711/1000000)⟩, ⟨357, true, (163707/500000)⟩, ⟨134, false, (21777/25000)⟩, ⟨13, true, (325687/1000000)⟩, ⟨123, true, (408543/1000000)⟩, ⟨139, true, (192331/500000)⟩, ⟨126, true, (448883/1000000)⟩, ⟨234, true, (408543/1000000)⟩, ⟨16, true, (91431/250000)⟩, ⟨49, true, (474563/1000000)⟩, ⟨34, true, (432819/1000000)⟩, ⟨29, true, (16217/50000)⟩, ⟨479, true, (201049/1000000)⟩, ⟨379, true, (99331/500000)⟩, ⟨469, true, (30539/250000)⟩, ⟨46, true, (57103/500000)⟩, ⟨369, true, (50033/250000)⟩, ⟨267, true, (56871/250000)⟩, ⟨247, true, (71291/250000)⟩, ⟨47, true, (90257/500000)⟩, ⟨27, true, (6917/50000)⟩, ⟨257, true, (37753/200000)⟩, ⟨149, true, (31069/200000)⟩, ⟨127, true, (128399/1000000)⟩, ⟨236, true, (222543/1000000)⟩, ⟨136, true, (205077/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 41, 42, 48, 52, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [40, 48, 59, 33, 34, 35, 26], ⟨367, true, (243083/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [41, 49, 60, 34, 61, 4, 25], ⟨467, true, (115751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [14, 5, 37, 58, 22, 15], ⟨36, true, (238567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [15, 6, 38, 59, 20, 17], ⟨236, true, (117991/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 53, 3, 57, 17, 22], ⟨17, true, (113201/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 54, 4, 58, 19, 21], ⟨127, true, (70191/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [10, 55, 5, 59, 42, 60], ⟨357, false, (469681/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 56, 6, 60, 64, 10], ⟨147, true, (142419/1000000)⟩⟩]
def state28 : List Endpoint := [⟨147, true, (142419/1000000)⟩, ⟨357, false, (469681/1000000)⟩, ⟨127, true, (70191/500000)⟩, ⟨17, true, (113201/1000000)⟩, ⟨236, true, (117991/500000)⟩, ⟨36, true, (238567/1000000)⟩, ⟨467, true, (115751/1000000)⟩, ⟨367, true, (243083/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 57, 7, 61, 63, 10], ⟨157, true, (63213/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [13, 58, 8, 62, 24, 10], ⟨179, true, (97373/1000000)⟩⟩, ⟨.polynomial 31, [7, 35, 66], ⟨34, true, (445773/1000000)⟩⟩, ⟨.polynomial 32, [74, 6, 2], ⟨15, true, (332627/1000000)⟩⟩, ⟨.polynomial 33, [75, 73, 19], ⟨59, true, (160733/500000)⟩⟩, ⟨.polynomial 55, [8, 18, 62], ⟨16, true, (185663/500000)⟩⟩, ⟨.polynomial 34, [10, 74, 70], ⟨234, true, (210991/500000)⟩⟩, ⟨.polynomial 74, [43, 9, 7], ⟨124, true, (113593/200000)⟩⟩]
def state29 : List Endpoint := [⟨124, true, (113593/200000)⟩, ⟨234, true, (210991/500000)⟩, ⟨16, true, (185663/500000)⟩, ⟨59, true, (160733/500000)⟩, ⟨15, true, (332627/1000000)⟩, ⟨34, true, (445773/1000000)⟩, ⟨179, true, (97373/1000000)⟩, ⟨157, true, (63213/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [47, 10, 7], ⟨125, true, (455573/1000000)⟩⟩, ⟨.polynomial 66, [11, 44, 66], ⟨126, true, (230433/500000)⟩⟩, ⟨.polynomial 75, [18, 71, 10], ⟨134, true, (10913/15625)⟩⟩, ⟨.polynomial 76, [30, 72, 10], ⟨135, true, (13671/25000)⟩⟩, ⟨.polynomial 35, [73, 19, 69], ⟨136, true, (429083/1000000)⟩⟩, ⟨.polynomial 77, [74, 44, 11], ⟨139, true, (77807/200000)⟩⟩, ⟨.polynomial 2, [88, 9, 43, 86, 67], ⟨25, true, (7737/31250)⟩⟩, ⟨.polynomial 56, [12, 2, 36, 79, 35], ⟨36, true, (254353/1000000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (254353/1000000)⟩, ⟨25, true, (7737/31250)⟩, ⟨139, true, (77807/200000)⟩, ⟨136, true, (429083/1000000)⟩, ⟨135, true, (13671/25000)⟩, ⟨134, true, (10913/15625)⟩, ⟨126, true, (230433/500000)⟩, ⟨125, true, (455573/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [9, 4, 38, 82, 36], ⟨235, true, (395761/1000000)⟩⟩, ⟨.polynomial 37, [10, 4, 39, 81, 37], ⟨236, true, (6287/25000)⟩⟩, ⟨.polynomial 38, [11, 79, 40, 26, 38], ⟨237, true, (262209/1000000)⟩⟩, ⟨.polynomial 7, [11, 83, 87, 8, 70], ⟨146, true, (178449/1000000)⟩⟩, ⟨.polynomial 57, [86, 60, 9, 79, 67], ⟨145, true, (13133/100000)⟩⟩, ⟨.polynomial 39, [93, 0, 17, 87, 65], ⟨45, true, (227499/1000000)⟩⟩, ⟨.polynomial 67, [5, 1, 13, 88, 66], ⟨245, true, (248377/1000000)⟩⟩, ⟨.polynomial 40, [89, 81, 11, 82, 68], ⟨359, true, (25099/100000)⟩⟩]
def state31 : List Endpoint := [⟨359, true, (25099/100000)⟩, ⟨245, true, (248377/1000000)⟩, ⟨45, true, (227499/1000000)⟩, ⟨145, true, (13133/100000)⟩, ⟨146, true, (178449/1000000)⟩, ⟨237, true, (262209/1000000)⟩, ⟨236, true, (6287/25000)⟩, ⟨235, true, (395761/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 58, [45, 81, 18, 85, 36], ⟨17, true, (114119/1000000)⟩⟩, ⟨.polynomial 68, [47, 82, 15, 86, 37], ⟨127, true, (17793/125000)⟩⟩, ⟨.polynomial 42, [15, 84, 12, 5, 70], ⟨149, true, (160951/1000000)⟩⟩, ⟨.polynomial 78, [16, 84, 88, 7, 39], ⟨147, true, (8973/62500)⟩⟩, ⟨.polynomial 11, [16, 85, 89, 38, 40], ⟨157, true, (63677/500000)⟩⟩, ⟨.polynomial 79, [90, 38, 15, 86, 41], ⟨179, true, (98089/1000000)⟩⟩, ⟨.polynomial 59, [23, 5, 19, 68, 52, 67, 79], ⟨37, true, (249317/1000000)⟩⟩, ⟨.polynomial 14, [24, 101, 20, 60, 53, 58, 80], ⟨39, true, (262211/500000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (262211/500000)⟩, ⟨37, true, (249317/1000000)⟩, ⟨179, true, (98089/1000000)⟩, ⟨157, true, (63677/500000)⟩, ⟨147, true, (8973/62500)⟩, ⟨149, true, (160951/1000000)⟩, ⟨127, true, (17793/125000)⟩, ⟨17, true, (114119/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨39, true, (262211/500000)⟩, ⟨37, true, (249317/1000000)⟩, ⟨179, true, (98089/1000000)⟩, ⟨157, true, (63677/500000)⟩, ⟨147, true, (8973/62500)⟩, ⟨149, true, (160951/1000000)⟩, ⟨127, true, (17793/125000)⟩, ⟨17, true, (114119/1000000)⟩, ⟨359, true, (25099/100000)⟩, ⟨245, true, (248377/1000000)⟩, ⟨45, true, (227499/1000000)⟩, ⟨145, true, (13133/100000)⟩, ⟨146, true, (178449/1000000)⟩, ⟨237, true, (262209/1000000)⟩, ⟨236, true, (6287/25000)⟩, ⟨235, true, (395761/1000000)⟩, ⟨36, true, (254353/1000000)⟩, ⟨25, true, (7737/31250)⟩, ⟨136, true, (429083/1000000)⟩, ⟨135, true, (13671/25000)⟩, ⟨134, true, (10913/15625)⟩, ⟨126, true, (230433/500000)⟩, ⟨234, true, (210991/500000)⟩, ⟨59, true, (160733/500000)⟩, ⟨357, false, (469681/1000000)⟩, ⟨467, true, (115751/1000000)⟩, ⟨347, true, (463013/1000000)⟩, ⟨56, true, (5409/20000)⟩, ⟨579, true, (67733/500000)⟩, ⟨457, true, (144779/1000000)⟩, ⟨569, true, (14021/100000)⟩, ⟨567, true, (179711/1000000)⟩, ⟨357, true, (163707/500000)⟩, ⟨134, false, (21777/25000)⟩, ⟨13, true, (325687/1000000)⟩, ⟨123, true, (408543/1000000)⟩, ⟨29, true, (16217/50000)⟩, ⟨479, true, (201049/1000000)⟩, ⟨379, true, (99331/500000)⟩, ⟨469, true, (30539/250000)⟩, ⟨27, true, (6917/50000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 27, 33, 38, 40, 46, 47, 48, 49, 50, 51, 52, 53, 54, 61, 62, 63, 64, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 60, [60, 21, 11, 14, 19, 62, 33], ⟨256, true, (243909/1000000)⟩⟩, ⟨.polynomial 43, [67, 62, 9, 41, 24, 14, 51], ⟨257, true, (203857/1000000)⟩⟩, ⟨.polynomial 44, [63, 36, 65, 37, 38, 59, 45], ⟨27, true, (145153/1000000)⟩⟩, ⟨.polynomial 45, [13, 60, 32, 37, 68, 23, 44], ⟨47, true, (2888/15625)⟩⟩, ⟨.polynomial 61, [31, 61, 35, 38, 69, 22, 45], ⟨67, true, (171409/1000000)⟩⟩, ⟨.polynomial 69, [14, 62, 34, 40, 3, 25, 46], ⟨247, true, (6231/20000)⟩⟩, ⟨.polynomial 62, [5, 63, 37, 41, 4, 24, 47], ⟨267, true, (254611/1000000)⟩⟩, ⟨.polynomial 46, [61, 66, 12, 65, 62, 25, 49], ⟨369, true, (51897/250000)⟩⟩]
def state33 : List Endpoint := [⟨369, true, (51897/250000)⟩, ⟨267, true, (254611/1000000)⟩, ⟨247, true, (6231/20000)⟩, ⟨67, true, (171409/1000000)⟩, ⟨47, true, (2888/15625)⟩, ⟨27, true, (145153/1000000)⟩, ⟨257, true, (203857/1000000)⟩, ⟨256, true, (243909/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 80, [19, 46, 62, 34, 63, 65, 32], ⟨149, true, (165643/1000000)⟩⟩, ⟨.polynomial 63, [77, 48, 9, 71, 45, 68, 56], ⟨46, true, (29979/250000)⟩⟩, ⟨.polynomial 70, [38, 69, 48, 66, 18, 35, 34], ⟨469, true, (25603/200000)⟩⟩, ⟨.polynomial 49, [33, 13, 31, 72, 46, 48, 57], ⟨379, true, (107521/500000)⟩⟩, ⟨.polynomial 51, [9, 75, 73], ⟨29, true, (331153/1000000)⟩⟩, ⟨.polynomial 20, [78, 20, 16], ⟨15, true, (334473/1000000)⟩⟩, ⟨.polynomial 64, [21, 9, 67], ⟨16, true, (11829/31250)⟩⟩, ⟨.polynomial 21, [29, 77, 74], ⟨234, true, (10937/25000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (10937/25000)⟩, ⟨16, true, (11829/31250)⟩, ⟨15, true, (334473/1000000)⟩, ⟨29, true, (331153/1000000)⟩, ⟨379, true, (107521/500000)⟩, ⟨469, true, (25603/200000)⟩, ⟨46, true, (29979/250000)⟩, ⟨149, true, (165643/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 71, [10, 22, 20], ⟨124, true, (298731/500000)⟩⟩, ⟨.polynomial 54, [15, 23, 20], ⟨125, true, (94711/200000)⟩⟩, ⟨.polynomial 72, [24, 11, 71], ⟨126, true, (97991/200000)⟩⟩, ⟨.polynomial 73, [25, 80, 21], ⟨129, true, (333433/1000000)⟩⟩, ⟨.polynomial 81, [79, 38, 32], ⟨134, true, (175133/250000)⟩⟩, ⟨.polynomial 22, [80, 13, 10], ⟨349, true, (428603/1000000)⟩⟩, ⟨.polynomial 82, [54, 79, 25], ⟨135, true, (68471/125000)⟩⟩, ⟨.polynomial 24, [80, 11, 25], ⟨139, true, (406131/1000000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (406131/1000000)⟩, ⟨135, true, (68471/125000)⟩, ⟨349, true, (428603/1000000)⟩, ⟨134, true, (175133/250000)⟩, ⟨129, true, (333433/1000000)⟩, ⟨126, true, (97991/200000)⟩, ⟨125, true, (94711/200000)⟩, ⟨124, true, (298731/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 26, [8], ⟨123, true, (10937/25000)⟩⟩, ⟨.polynomial 27, [11], ⟨13, true, (334473/1000000)⟩⟩, ⟨.polynomial 28, [37], ⟨134, false, (86867/100000)⟩⟩, ⟨.polynomial 28, [6], ⟨145, false, (74867/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [80, 89, 91, 25, 94, 43, 36], ⟨357, true, (335219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [81, 90, 92, 26, 39, 38, 84], ⟨457, true, (74493/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [82, 91, 93, 27, 57, 29, 60], ⟨567, true, (11587/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [82, 90, 21, 47, 54, 39, 86], ⟨569, true, (3541/25000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (3541/25000)⟩, ⟨567, true, (11587/62500)⟩, ⟨457, true, (74493/500000)⟩, ⟨357, true, (335219/1000000)⟩, ⟨145, false, (74867/250000)⟩, ⟨134, false, (86867/100000)⟩, ⟨13, true, (334473/1000000)⟩, ⟨123, true, (10937/25000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨569, true, (3541/25000)⟩, ⟨567, true, (11587/62500)⟩, ⟨457, true, (74493/500000)⟩, ⟨357, true, (335219/1000000)⟩, ⟨145, false, (74867/250000)⟩, ⟨134, false, (86867/100000)⟩, ⟨13, true, (334473/1000000)⟩, ⟨123, true, (10937/25000)⟩, ⟨139, true, (406131/1000000)⟩, ⟨135, true, (68471/125000)⟩, ⟨349, true, (428603/1000000)⟩, ⟨134, true, (175133/250000)⟩, ⟨129, true, (333433/1000000)⟩, ⟨126, true, (97991/200000)⟩, ⟨125, true, (94711/200000)⟩, ⟨124, true, (298731/500000)⟩, ⟨234, true, (10937/25000)⟩, ⟨16, true, (11829/31250)⟩, ⟨29, true, (331153/1000000)⟩, ⟨379, true, (107521/500000)⟩, ⟨469, true, (25603/200000)⟩, ⟨149, true, (165643/1000000)⟩, ⟨369, true, (51897/250000)⟩, ⟨267, true, (254611/1000000)⟩, ⟨247, true, (6231/20000)⟩, ⟨47, true, (2888/15625)⟩, ⟨27, true, (145153/1000000)⟩, ⟨257, true, (203857/1000000)⟩, ⟨37, true, (249317/1000000)⟩, ⟨179, true, (98089/1000000)⟩, ⟨147, true, (8973/62500)⟩, ⟨127, true, (17793/125000)⟩, ⟨17, true, (114119/1000000)⟩, ⟨45, true, (227499/1000000)⟩, ⟨145, true, (13133/100000)⟩, ⟨236, true, (6287/25000)⟩, ⟨25, true, (7737/31250)⟩, ⟨136, true, (429083/1000000)⟩, ⟨59, true, (160733/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 33, 34, 36, 38, 39, 42, 43, 46, 49, 50, 55, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 30, 32, 25, 38, 52, 51], ⟨579, true, (1707/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [46, 57, 60, 36, 37, 64, 34], ⟨56, true, (68673/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 58, 61, 37, 28, 30, 27], ⟨67, true, (3499/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [48, 59, 62, 38, 10, 8], ⟨136, false, (281107/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [49, 60, 63, 39, 19, 15], ⟨146, true, (91451/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 61, 64, 40, 19, 14, 39], ⟨156, true, (119117/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [51, 62, 65, 41, 18, 14, 27], ⟨169, true, (223173/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [49, 36, 65, 38, 23, 18, 17], ⟨347, true, (240291/500000)⟩⟩]
def state37 : List Endpoint := [⟨347, true, (240291/500000)⟩, ⟨169, true, (223173/1000000)⟩, ⟨156, true, (119117/500000)⟩, ⟨146, true, (91451/500000)⟩, ⟨136, false, (281107/500000)⟩, ⟨67, true, (3499/20000)⟩, ⟨56, true, (68673/250000)⟩, ⟨579, true, (1707/12500)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [50, 37, 66, 39, 43, 45, 30], ⟨367, true, (16067/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [51, 38, 67, 40, 68, 4, 29], ⟨467, true, (29879/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [15, 5, 47, 66, 26, 17], ⟨236, true, (262931/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 61, 2, 65, 17, 28], ⟨17, true, (58971/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 62, 3, 66, 19, 25], ⟨127, true, (153413/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [9, 63, 4, 67, 52, 68], ⟨357, false, (93417/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 64, 5, 68, 25, 9], ⟨147, true, (29227/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 65, 6, 69, 24, 9], ⟨157, true, (65009/500000)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (65009/500000)⟩, ⟨147, true, (29227/200000)⟩, ⟨357, false, (93417/200000)⟩, ⟨127, true, (153413/1000000)⟩, ⟨17, true, (58971/500000)⟩, ⟨236, true, (262931/1000000)⟩, ⟨467, true, (29879/250000)⟩, ⟨367, true, (16067/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [12, 66, 7, 70, 24, 9], ⟨179, true, (104097/1000000)⟩⟩, ⟨.polynomial 32, [79, 5, 1], ⟨15, true, (2131/6250)⟩⟩, ⟨.polynomial 33, [80, 78, 17], ⟨59, true, (1008/3125)⟩⟩, ⟨.polynomial 55, [7, 16, 69], ⟨16, true, (96473/250000)⟩⟩, ⟨.polynomial 34, [9, 79, 76], ⟨234, true, (448931/1000000)⟩⟩, ⟨.polynomial 74, [45, 8, 6], ⟨124, true, (305549/500000)⟩⟩, ⟨.polynomial 65, [49, 9, 6], ⟨125, true, (60911/125000)⟩⟩, ⟨.polynomial 66, [10, 46, 73], ⟨126, true, (15657/31250)⟩⟩]
def state39 : List Endpoint := [⟨126, true, (15657/31250)⟩, ⟨125, true, (60911/125000)⟩, ⟨124, true, (305549/500000)⟩, ⟨234, true, (448931/1000000)⟩, ⟨16, true, (96473/250000)⟩, ⟨59, true, (1008/3125)⟩, ⟨15, true, (2131/6250)⟩, ⟨179, true, (104097/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 83, [11, 82, 7], ⟨129, true, (35051/100000)⟩⟩, ⟨.polynomial 75, [17, 79, 10], ⟨134, true, (719717/1000000)⟩⟩, ⟨.polynomial 76, [29, 80, 10], ⟨135, true, (558237/1000000)⟩⟩, ⟨.polynomial 35, [81, 18, 77], ⟨136, true, (6923/15625)⟩⟩, ⟨.polynomial 77, [82, 47, 11], ⟨139, true, (412139/1000000)⟩⟩, ⟨.polynomial 2, [94, 10, 47, 92, 76], ⟨25, true, (252151/1000000)⟩⟩, ⟨.polynomial 36, [9, 3, 37, 87, 35], ⟨235, true, (26813/62500)⟩⟩, ⟨.polynomial 37, [10, 3, 38, 87, 36], ⟨236, true, (275817/1000000)⟩⟩]
def state40 : List Endpoint := [⟨236, true, (275817/1000000)⟩, ⟨235, true, (26813/62500)⟩, ⟨25, true, (252151/1000000)⟩, ⟨139, true, (412139/1000000)⟩, ⟨136, true, (6923/15625)⟩, ⟨135, true, (558237/1000000)⟩, ⟨134, true, (719717/1000000)⟩, ⟨129, true, (35051/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨236, true, (275817/1000000)⟩, ⟨235, true, (26813/62500)⟩, ⟨25, true, (252151/1000000)⟩, ⟨139, true, (412139/1000000)⟩, ⟨136, true, (6923/15625)⟩, ⟨135, true, (558237/1000000)⟩, ⟨134, true, (719717/1000000)⟩, ⟨129, true, (35051/100000)⟩, ⟨126, true, (15657/31250)⟩, ⟨125, true, (60911/125000)⟩, ⟨124, true, (305549/500000)⟩, ⟨234, true, (448931/1000000)⟩, ⟨16, true, (96473/250000)⟩, ⟨59, true, (1008/3125)⟩, ⟨15, true, (2131/6250)⟩, ⟨357, false, (93417/200000)⟩, ⟨467, true, (29879/250000)⟩, ⟨347, true, (240291/500000)⟩, ⟨169, true, (223173/1000000)⟩, ⟨156, true, (119117/500000)⟩, ⟨136, false, (281107/500000)⟩, ⟨56, true, (68673/250000)⟩, ⟨579, true, (1707/12500)⟩, ⟨569, true, (3541/25000)⟩, ⟨567, true, (11587/62500)⟩, ⟨457, true, (74493/500000)⟩, ⟨357, true, (335219/1000000)⟩, ⟨145, false, (74867/250000)⟩, ⟨134, false, (86867/100000)⟩, ⟨13, true, (334473/1000000)⟩, ⟨123, true, (10937/25000)⟩, ⟨349, true, (428603/1000000)⟩, ⟨29, true, (331153/1000000)⟩, ⟨379, true, (107521/500000)⟩, ⟨149, true, (165643/1000000)⟩, ⟨47, true, (2888/15625)⟩, ⟨27, true, (145153/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 22, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 50, 51, 53, 57, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [11, 52, 30, 17, 28], ⟨237, true, (290093/1000000)⟩⟩, ⟨.polynomial 84, [12, 4, 31, 32, 29], ⟨239, true, (428847/1000000)⟩⟩, ⟨.polynomial 7, [12, 56, 59, 8, 45], ⟨146, true, (93763/500000)⟩⟩, ⟨.polynomial 57, [58, 37, 9, 53, 42], ⟨145, true, (27443/200000)⟩⟩, ⟨.polynomial 39, [65, 0, 18, 59, 41], ⟨45, true, (4703/20000)⟩⟩, ⟨.polynomial 67, [6, 1, 14, 60, 42], ⟨245, true, (270207/1000000)⟩⟩, ⟨.polynomial 40, [61, 55, 11, 56, 33], ⟨359, true, (65001/250000)⟩⟩, ⟨.polynomial 58, [36, 55, 19, 59, 27], ⟨17, true, (2979/25000)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (2979/25000)⟩, ⟨359, true, (65001/250000)⟩, ⟨245, true, (270207/1000000)⟩, ⟨45, true, (4703/20000)⟩, ⟨145, true, (27443/200000)⟩, ⟨146, true, (93763/500000)⟩, ⟨239, true, (428847/1000000)⟩, ⟨237, true, (290093/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [38, 56, 16, 60, 28], ⟨127, true, (38811/250000)⟩⟩, ⟨.polynomial 42, [15, 58, 12, 5, 46], ⟨149, true, (171269/1000000)⟩⟩, ⟨.polynomial 78, [16, 58, 62, 7, 30], ⟨147, true, (150073/1000000)⟩⟩, ⟨.polynomial 11, [16, 59, 63, 30, 31], ⟨157, true, (527/4000)⟩⟩, ⟨.polynomial 79, [64, 30, 15, 60, 32], ⟨179, true, (105091/1000000)⟩⟩, ⟨.polynomial 85, [30, 35, 46, 38, 28], ⟨479, true, (209097/1000000)⟩⟩, ⟨.polynomial 86, [46, 7, 27, 12, 59], ⟨259, true, (270001/1000000)⟩⟩, ⟨.polynomial 59, [26, 7, 21, 51, 45, 50, 56], ⟨37, true, (68119/250000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (68119/250000)⟩, ⟨259, true, (270001/1000000)⟩, ⟨479, true, (209097/1000000)⟩, ⟨179, true, (105091/1000000)⟩, ⟨157, true, (527/4000)⟩, ⟨147, true, (150073/1000000)⟩, ⟨149, true, (171269/1000000)⟩, ⟨127, true, (38811/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 60, [71, 24, 12, 16, 21, 73, 44], ⟨256, true, (66063/250000)⟩⟩, ⟨.polynomial 43, [78, 73, 10, 53, 30, 16, 62], ⟨257, true, (109327/500000)⟩⟩, ⟨.polynomial 87, [73, 25, 14, 16, 24, 3, 55], ⟨249, true, (486769/1000000)⟩⟩, ⟨.polynomial 44, [75, 48, 77, 49, 51, 71, 57], ⟨27, true, (7563/50000)⟩⟩, ⟨.polynomial 45, [15, 72, 45, 49, 80, 26, 57], ⟨47, true, (4807/25000)⟩⟩, ⟨.polynomial 61, [42, 73, 45, 50, 81, 25, 58], ⟨67, true, (89293/500000)⟩⟩, ⟨.polynomial 69, [16, 74, 47, 52, 4, 28, 59], ⟨247, true, (171759/500000)⟩⟩, ⟨.polynomial 62, [6, 75, 47, 53, 5, 27, 60], ⟨267, true, (280943/1000000)⟩⟩]
def state43 : List Endpoint := [⟨267, true, (280943/1000000)⟩, ⟨247, true, (171759/500000)⟩, ⟨67, true, (89293/500000)⟩, ⟨47, true, (4807/25000)⟩, ⟨27, true, (7563/50000)⟩, ⟨249, true, (486769/1000000)⟩, ⟨257, true, (109327/500000)⟩, ⟨256, true, (66063/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 46, [73, 78, 14, 77, 74, 28, 51], ⟨369, true, (43933/200000)⟩⟩, ⟨.polynomial 80, [21, 58, 74, 42, 75, 77, 40], ⟨149, true, (5543/31250)⟩⟩, ⟨.polynomial 70, [48, 80, 59, 77, 19, 42, 41], ⟨469, true, (27307/200000)⟩⟩, ⟨.polynomial 49, [38, 14, 33, 83, 57, 13, 68], ⟨379, true, (234557/1000000)⟩⟩, ⟨.polynomial 50, [83, 15, 24, 0, 34, 50, 65], ⟨479, true, (110811/500000)⟩⟩, ⟨.polynomial 51, [9, 87, 85], ⟨29, true, (16863/50000)⟩⟩, ⟨.polynomial 53, [9, 88, 1], ⟨49, true, (253451/500000)⟩⟩, ⟨.polynomial 20, [91, 23, 19], ⟨15, true, (34391/100000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (34391/100000)⟩, ⟨49, true, (253451/500000)⟩, ⟨29, true, (16863/50000)⟩, ⟨479, true, (110811/500000)⟩, ⟨379, true, (234557/1000000)⟩, ⟨469, true, (27307/200000)⟩, ⟨149, true, (5543/31250)⟩, ⟨369, true, (43933/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨15, true, (34391/100000)⟩, ⟨49, true, (253451/500000)⟩, ⟨29, true, (16863/50000)⟩, ⟨479, true, (110811/500000)⟩, ⟨379, true, (234557/1000000)⟩, ⟨469, true, (27307/200000)⟩, ⟨149, true, (5543/31250)⟩, ⟨369, true, (43933/200000)⟩, ⟨267, true, (280943/1000000)⟩, ⟨247, true, (171759/500000)⟩, ⟨67, true, (89293/500000)⟩, ⟨47, true, (4807/25000)⟩, ⟨27, true, (7563/50000)⟩, ⟨249, true, (486769/1000000)⟩, ⟨257, true, (109327/500000)⟩, ⟨256, true, (66063/250000)⟩, ⟨37, true, (68119/250000)⟩, ⟨179, true, (105091/1000000)⟩, ⟨157, true, (527/4000)⟩, ⟨147, true, (150073/1000000)⟩, ⟨127, true, (38811/250000)⟩, ⟨17, true, (2979/25000)⟩, ⟨359, true, (65001/250000)⟩, ⟨245, true, (270207/1000000)⟩, ⟨45, true, (4703/20000)⟩, ⟨145, true, (27443/200000)⟩, ⟨236, true, (275817/1000000)⟩, ⟨235, true, (26813/62500)⟩, ⟨25, true, (252151/1000000)⟩, ⟨136, true, (6923/15625)⟩, ⟨59, true, (1008/3125)⟩, ⟨347, true, (240291/500000)⟩, ⟨56, true, (68673/250000)⟩, ⟨569, true, (3541/25000)⟩, ⟨357, true, (335219/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (12038020531/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 25, 26, 27, 28, 32, 33, 34, 36, 45, 49, 53, 55, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [21, 10, 46], ⟨16, true, (195373/500000)⟩⟩, ⟨.polynomial 21, [27, 56, 53], ⟨234, true, (461817/1000000)⟩⟩, ⟨.polynomial 71, [11, 22, 21], ⟨124, true, (129767/200000)⟩⟩, ⟨.polynomial 54, [17, 23, 21], ⟨125, true, (31603/62500)⟩⟩, ⟨.polynomial 72, [24, 12, 50], ⟨126, true, (529187/1000000)⟩⟩, ⟨.polynomial 73, [25, 59, 22], ⟨129, true, (70667/200000)⟩⟩, ⟨.polynomial 88, [37, 56, 25], ⟨134, true, (144731/200000)⟩⟩, ⟨.polynomial 22, [59, 14, 12], ⟨349, true, (1123/2500)⟩⟩]
def state45 : List Endpoint := [⟨349, true, (1123/2500)⟩, ⟨134, true, (144731/200000)⟩, ⟨129, true, (70667/200000)⟩, ⟨126, true, (529187/1000000)⟩, ⟨125, true, (31603/62500)⟩, ⟨124, true, (129767/200000)⟩, ⟨234, true, (461817/1000000)⟩, ⟨16, true, (195373/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 82, [42, 58, 26], ⟨135, true, (559969/1000000)⟩⟩, ⟨.polynomial 24, [59, 13, 26], ⟨139, true, (54081/125000)⟩⟩, ⟨.polynomial 26, [8], ⟨123, true, (461817/1000000)⟩⟩, ⟨.polynomial 27, [11], ⟨13, true, (34391/100000)⟩⟩, ⟨.polynomial 28, [37], ⟨134, false, (172557/200000)⟩⟩, ⟨.polynomial 28, [6], ⟨145, false, (55269/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [59, 68, 70, 26, 38, 37, 62], ⟨457, true, (154679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [60, 69, 71, 27, 47, 30, 48], ⟨567, true, (95509/500000)⟩⟩]
def state46 : List Endpoint := [⟨567, true, (95509/500000)⟩, ⟨457, true, (154679/1000000)⟩, ⟨145, false, (55269/200000)⟩, ⟨134, false, (172557/200000)⟩, ⟨13, true, (34391/100000)⟩, ⟨123, true, (461817/1000000)⟩, ⟨139, true, (54081/125000)⟩, ⟨135, true, (559969/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [58, 35, 37, 27, 46, 64, 63], ⟨579, true, (2168/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 69, 72, 43, 45, 76, 41], ⟨56, true, (28083/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 70, 73, 44, 30, 34, 29], ⟨67, true, (185483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 71, 74, 45, 8, 6], ⟨136, false, (277279/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [61, 72, 75, 46, 17, 13], ⟨146, true, (193399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [62, 73, 76, 47, 17, 12, 46], ⟨156, true, (124351/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [63, 74, 77, 48, 16, 12, 28], ⟨169, true, (238141/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [61, 40, 77, 43, 21, 16, 15], ⟨347, true, (502551/1000000)⟩⟩]
def state47 : List Endpoint := [⟨347, true, (502551/1000000)⟩, ⟨169, true, (238141/1000000)⟩, ⟨156, true, (124351/500000)⟩, ⟨146, true, (193399/1000000)⟩, ⟨136, false, (277279/500000)⟩, ⟨67, true, (185483/1000000)⟩, ⟨56, true, (28083/100000)⟩, ⟨579, true, (2168/15625)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [62, 41, 78, 44, 51, 15, 46], ⟨357, true, (87681/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [63, 42, 79, 45, 51, 54, 32], ⟨367, true, (272673/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [64, 43, 80, 46, 81, 5, 31], ⟨467, true, (124981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [14, 6, 56, 79, 25, 16], ⟨236, true, (286939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 47, 78, 4, 15], ⟨347, false, (9683/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [0, 2, 3, 81, 0], ⟨346, false, (111029/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 76, 4, 80, 18, 29], ⟨17, true, (61601/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [11, 77, 5, 81, 29, 70, 86], ⟨247, false, (489473/1000000)⟩⟩]
def state48 : List Endpoint := [⟨247, false, (489473/1000000)⟩, ⟨17, true, (61601/500000)⟩, ⟨346, false, (111029/500000)⟩, ⟨347, false, (9683/15625)⟩, ⟨236, true, (286939/1000000)⟩, ⟨467, true, (124981/1000000)⟩, ⟨367, true, (272673/1000000)⟩, ⟨357, true, (87681/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [12, 78, 6, 82, 21, 27], ⟨127, true, (10387/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [13, 79, 7, 83, 20, 3], ⟨347, false, (122129/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [14, 80, 8, 84, 69, 85], ⟨357, false, (463579/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 81, 9, 85, 28, 14], ⟨147, true, (15379/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 82, 10, 86, 27, 14], ⟨157, true, (27123/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [17, 83, 11, 87, 27, 14], ⟨179, true, (28123/250000)⟩⟩, ⟨.polynomial 89, [49, 7, 2], ⟨14, true, (58659/125000)⟩⟩, ⟨.polynomial 32, [97, 8, 2], ⟨15, true, (351817/1000000)⟩⟩]
def state49 : List Endpoint := [⟨15, true, (351817/1000000)⟩, ⟨14, true, (58659/125000)⟩, ⟨179, true, (28123/250000)⟩, ⟨157, true, (27123/200000)⟩, ⟨147, true, (15379/100000)⟩, ⟨357, false, (463579/1000000)⟩, ⟨347, false, (122129/200000)⟩, ⟨127, true, (10387/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨15, true, (351817/1000000)⟩, ⟨14, true, (58659/125000)⟩, ⟨179, true, (28123/250000)⟩, ⟨157, true, (27123/200000)⟩, ⟨147, true, (15379/100000)⟩, ⟨357, false, (463579/1000000)⟩, ⟨347, false, (122129/200000)⟩, ⟨127, true, (10387/62500)⟩, ⟨247, false, (489473/1000000)⟩, ⟨17, true, (61601/500000)⟩, ⟨236, true, (286939/1000000)⟩, ⟨467, true, (124981/1000000)⟩, ⟨367, true, (272673/1000000)⟩, ⟨357, true, (87681/250000)⟩, ⟨347, true, (502551/1000000)⟩, ⟨169, true, (238141/1000000)⟩, ⟨156, true, (124351/500000)⟩, ⟨136, false, (277279/500000)⟩, ⟨67, true, (185483/1000000)⟩, ⟨56, true, (28083/100000)⟩, ⟨579, true, (2168/15625)⟩, ⟨567, true, (95509/500000)⟩, ⟨457, true, (154679/1000000)⟩, ⟨145, false, (55269/200000)⟩, ⟨134, false, (172557/200000)⟩, ⟨13, true, (34391/100000)⟩, ⟨123, true, (461817/1000000)⟩, ⟨349, true, (1123/2500)⟩, ⟨49, true, (253451/500000)⟩, ⟨29, true, (16863/50000)⟩, ⟨479, true, (110811/500000)⟩, ⟨379, true, (234557/1000000)⟩, ⟨469, true, (27307/200000)⟩, ⟨149, true, (5543/31250)⟩, ⟨267, true, (280943/1000000)⟩, ⟨247, true, (171759/500000)⟩, ⟨47, true, (4807/25000)⟩, ⟨27, true, (7563/50000)⟩, ⟨249, true, (486769/1000000)⟩, ⟨257, true, (109327/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 33, [62, 60, 20], ⟨59, true, (20297/62500)⟩⟩, ⟨.polynomial 55, [10, 19, 51], ⟨16, true, (80337/200000)⟩⟩, ⟨.polynomial 34, [12, 61, 58], ⟨234, true, (472939/1000000)⟩⟩, ⟨.polynomial 74, [38, 10, 7], ⟨124, true, (1327/2000)⟩⟩, ⟨.polynomial 65, [43, 11, 7], ⟨125, true, (520461/1000000)⟩⟩, ⟨.polynomial 66, [12, 39, 55], ⟨126, true, (108027/200000)⟩⟩, ⟨.polynomial 83, [13, 64, 8], ⟨129, true, (92921/250000)⟩⟩, ⟨.polynomial 75, [21, 61, 11], ⟨134, true, (749341/1000000)⟩⟩]
def state50 : List Endpoint := [⟨134, true, (749341/1000000)⟩, ⟨129, true, (92921/250000)⟩, ⟨126, true, (108027/200000)⟩, ⟨125, true, (520461/1000000)⟩, ⟨124, true, (1327/2000)⟩, ⟨234, true, (472939/1000000)⟩, ⟨16, true, (80337/200000)⟩, ⟨59, true, (20297/62500)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 76, [21, 62, 11], ⟨135, true, (579339/1000000)⟩⟩, ⟨.polynomial 35, [63, 21, 59], ⟨136, true, (458673/1000000)⟩⟩, ⟨.polynomial 77, [64, 41, 12], ⟨139, true, (440049/1000000)⟩⟩, ⟨.polynomial 90, [76, 49, 40, 8, 56], ⟨24, true, (271947/1000000)⟩⟩, ⟨.polynomial 36, [9, 3, 38, 69, 36], ⟨235, true, (93381/200000)⟩⟩, ⟨.polynomial 37, [10, 3, 39, 69, 37], ⟨236, true, (150601/500000)⟩⟩, ⟨.polynomial 38, [11, 68, 40, 28, 38], ⟨237, true, (12799/40000)⟩⟩, ⟨.polynomial 84, [12, 4, 41, 42, 39], ⟨239, true, (240827/500000)⟩⟩]
def state51 : List Endpoint := [⟨239, true, (240827/500000)⟩, ⟨237, true, (12799/40000)⟩, ⟨236, true, (150601/500000)⟩, ⟨235, true, (93381/200000)⟩, ⟨24, true, (271947/1000000)⟩, ⟨139, true, (440049/1000000)⟩, ⟨136, true, (458673/1000000)⟩, ⟨135, true, (579339/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 7, [12, 72, 75, 8, 62], ⟨146, true, (39817/200000)⟩⟩, ⟨.polynomial 57, [74, 50, 9, 69, 59], ⟨145, true, (72263/500000)⟩⟩, ⟨.polynomial 39, [81, 0, 18, 75, 58], ⟨45, true, (244851/1000000)⟩⟩, ⟨.polynomial 67, [6, 1, 14, 76, 59], ⟨245, true, (294991/1000000)⟩⟩, ⟨.polynomial 40, [77, 71, 11, 72, 43], ⟨359, true, (288861/1000000)⟩⟩, ⟨.polynomial 58, [46, 71, 19, 75, 38], ⟨17, true, (125037/1000000)⟩⟩, ⟨.polynomial 68, [48, 72, 16, 76, 39], ⟨127, true, (42007/250000)⟩⟩, ⟨.polynomial 78, [15, 73, 77, 6, 40], ⟨147, true, (39763/250000)⟩⟩]
def state52 : List Endpoint := [⟨147, true, (39763/250000)⟩, ⟨127, true, (42007/250000)⟩, ⟨17, true, (125037/1000000)⟩, ⟨359, true, (288861/1000000)⟩, ⟨245, true, (294991/1000000)⟩, ⟨45, true, (244851/1000000)⟩, ⟨145, true, (72263/500000)⟩, ⟨146, true, (39817/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 11, [15, 74, 78, 40, 41], ⟨157, true, (138863/1000000)⟩⟩, ⟨.polynomial 79, [79, 40, 14, 75, 42], ⟨179, true, (113733/1000000)⟩⟩, ⟨.polynomial 91, [63, 40, 62, 11, 34], ⟨37, true, (280997/1000000)⟩⟩, ⟨.polynomial 92, [0, 49, 89, 41, 32], ⟨47, true, (12161/62500)⟩⟩, ⟨.polynomial 93, [13, 58, 86, 42, 36], ⟨379, true, (120181/500000)⟩⟩, ⟨.polynomial 85, [43, 49, 0, 51, 34], ⟨479, true, (28827/125000)⟩⟩, ⟨.polynomial 86, [59, 9, 29, 14, 78], ⟨259, true, (305383/1000000)⟩⟩, ⟨.polynomial 59, [28, 9, 23, 68, 57, 3, 75], ⟨37, true, (37413/125000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (37413/125000)⟩, ⟨259, true, (305383/1000000)⟩, ⟨479, true, (28827/125000)⟩, ⟨379, true, (120181/500000)⟩, ⟨47, true, (12161/62500)⟩, ⟨37, true, (280997/1000000)⟩, ⟨179, true, (113733/1000000)⟩, ⟨157, true, (138863/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 94, [89, 10, 14, 0, 24, 94, 72], ⟨47, true, (51259/250000)⟩⟩, ⟨.polynomial 14, [30, 94, 25, 62, 59, 61, 77], ⟨39, true, (151399/250000)⟩⟩, ⟨.polynomial 60, [91, 28, 16, 20, 25, 93, 58], ⟨256, true, (143783/500000)⟩⟩, ⟨.polynomial 43, [98, 93, 14, 72, 34, 20, 83], ⟨257, true, (14891/62500)⟩⟩, ⟨.polynomial 95, [93, 13, 18, 21, 28, 0, 76], ⟨247, true, (376781/1000000)⟩⟩, ⟨.polynomial 95, [77, 45, 94, 14, 19, 22, 29], ⟨257, false, (173343/500000)⟩⟩, ⟨.polynomial 96, [20, 96, 89, 1, 90, 15, 0], ⟨149, true, (184917/1000000)⟩⟩, ⟨.polynomial 87, [96, 32, 21, 23, 31, 8, 79], ⟨249, true, (557763/1000000)⟩⟩]
def state54 : List Endpoint := [⟨249, true, (557763/1000000)⟩, ⟨149, true, (184917/1000000)⟩, ⟨257, false, (173343/500000)⟩, ⟨247, true, (376781/1000000)⟩, ⟨257, true, (14891/62500)⟩, ⟨256, true, (143783/500000)⟩, ⟨39, true, (151399/250000)⟩, ⟨47, true, (51259/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨249, true, (557763/1000000)⟩, ⟨149, true, (184917/1000000)⟩, ⟨257, true, (14891/62500)⟩, ⟨256, true, (143783/500000)⟩, ⟨39, true, (151399/250000)⟩, ⟨47, true, (51259/250000)⟩, ⟨37, true, (37413/125000)⟩, ⟨259, true, (305383/1000000)⟩, ⟨479, true, (28827/125000)⟩, ⟨379, true, (120181/500000)⟩, ⟨179, true, (113733/1000000)⟩, ⟨157, true, (138863/1000000)⟩, ⟨147, true, (39763/250000)⟩, ⟨127, true, (42007/250000)⟩, ⟨17, true, (125037/1000000)⟩, ⟨359, true, (288861/1000000)⟩, ⟨245, true, (294991/1000000)⟩, ⟨45, true, (244851/1000000)⟩, ⟨145, true, (72263/500000)⟩, ⟨236, true, (150601/500000)⟩, ⟨235, true, (93381/200000)⟩, ⟨24, true, (271947/1000000)⟩, ⟨136, true, (458673/1000000)⟩, ⟨135, true, (579339/1000000)⟩, ⟨134, true, (749341/1000000)⟩, ⟨234, true, (472939/1000000)⟩, ⟨59, true, (20297/62500)⟩, ⟨14, true, (58659/125000)⟩, ⟨357, false, (463579/1000000)⟩, ⟨347, false, (122129/200000)⟩, ⟨247, false, (489473/1000000)⟩, ⟨467, true, (124981/1000000)⟩, ⟨347, true, (502551/1000000)⟩, ⟨56, true, (28083/100000)⟩, ⟨579, true, (2168/15625)⟩, ⟨567, true, (95509/500000)⟩, ⟨457, true, (154679/1000000)⟩, ⟨145, false, (55269/200000)⟩, ⟨13, true, (34391/100000)⟩, ⟨123, true, (461817/1000000)⟩, ⟨29, true, (16863/50000)⟩, ⟨469, true, (27307/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 30, 31, 32, 37, 39, 41, 45, 46, 48, 51, 54, 59, 60, 61, 62, 63, 65, 66, 69, 72, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 44, [59, 38, 61, 39, 40, 55, 43], ⟨27, true, (156729/1000000)⟩⟩, ⟨.polynomial 61, [34, 56, 36, 39, 63, 23, 43], ⟨67, true, (373/2000)⟩⟩, ⟨.polynomial 69, [32, 44, 18, 57, 38, 41, 26], ⟨257, false, (169511/500000)⟩⟩, ⟨.polynomial 69, [19, 58, 39, 42, 5, 27, 45], ⟨247, true, (192373/500000)⟩⟩, ⟨.polynomial 97, [34, 47, 63, 28, 4, 59, 43], ⟨479, false, (22781/50000)⟩⟩, ⟨.polynomial 62, [8, 60, 40, 44, 7, 27, 47], ⟨267, true, (311013/1000000)⟩⟩, ⟨.polynomial 98, [3, 49, 65, 29, 13, 61, 45], ⟨579, false, (12789/40000)⟩⟩, ⟨.polynomial 99, [28, 29, 34, 26, 71, 64, 52], ⟨36, true, (313441/1000000)⟩⟩]
def state55 : List Endpoint := [⟨36, true, (313441/1000000)⟩, ⟨579, false, (12789/40000)⟩, ⟨267, true, (311013/1000000)⟩, ⟨479, false, (22781/50000)⟩, ⟨247, true, (192373/500000)⟩, ⟨257, false, (169511/500000)⟩, ⟨67, true, (373/2000)⟩, ⟨27, true, (156729/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 46, [60, 65, 9, 64, 61, 30, 45], ⟨369, true, (15493/62500)⟩⟩, ⟨.polynomial 80, [27, 18, 61, 41, 62, 64, 37], ⟨149, true, (19441/100000)⟩⟩, ⟨.polynomial 63, [75, 51, 14, 70, 50, 67, 56], ⟨46, true, (133313/1000000)⟩⟩, ⟨.polynomial 70, [45, 68, 20, 65, 26, 42, 39], ⟨469, true, (38483/250000)⟩⟩, ⟨.polynomial 100, [37, 23, 36, 14, 51, 48, 57], ⟨357, true, (180059/500000)⟩⟩, ⟨.polynomial 49, [38, 23, 37, 72, 52, 21, 58], ⟨379, true, (131193/500000)⟩⟩, ⟨.polynomial 51, [13, 75, 73], ⟨29, true, (342729/1000000)⟩⟩, ⟨.polynomial 20, [77, 29, 26], ⟨15, true, (3569/10000)⟩⟩]
def state56 : List Endpoint := [⟨15, true, (3569/10000)⟩, ⟨29, true, (342729/1000000)⟩, ⟨379, true, (131193/500000)⟩, ⟨357, true, (180059/500000)⟩, ⟨469, true, (38483/250000)⟩, ⟨46, true, (133313/1000000)⟩, ⟨149, true, (19441/100000)⟩, ⟨369, true, (15493/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 64, [30, 14, 67], ⟨16, true, (404537/1000000)⟩⟩, ⟨.polynomial 21, [36, 77, 74], ⟨234, true, (243601/500000)⟩⟩, ⟨.polynomial 71, [14, 31, 30], ⟨124, true, (355913/500000)⟩⟩, ⟨.polynomial 54, [21, 32, 30], ⟨125, true, (545147/1000000)⟩⟩, ⟨.polynomial 72, [33, 14, 71], ⟨126, true, (572041/1000000)⟩⟩, ⟨.polynomial 73, [34, 80, 31], ⟨129, true, (374761/1000000)⟩⟩, ⟨.polynomial 88, [54, 77, 34], ⟨134, true, (754603/1000000)⟩⟩, ⟨.polynomial 22, [80, 14, 11], ⟨349, true, (24741/50000)⟩⟩]
def state57 : List Endpoint := [⟨349, true, (24741/50000)⟩, ⟨134, true, (754603/1000000)⟩, ⟨129, true, (374761/1000000)⟩, ⟨126, true, (572041/1000000)⟩, ⟨125, true, (545147/1000000)⟩, ⟨124, true, (355913/500000)⟩, ⟨234, true, (243601/500000)⟩, ⟨16, true, (404537/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 101, [53, 10, 19], ⟨349, false, (803879/1000000)⟩⟩, ⟨.polynomial 82, [12, 80, 36], ⟨135, true, (591981/1000000)⟩⟩, ⟨.polynomial 102, [54, 12, 19], ⟨359, false, (260459/500000)⟩⟩, ⟨.polynomial 24, [82, 13, 37], ⟨139, true, (469119/1000000)⟩⟩, ⟨.polynomial 26, [10], ⟨123, true, (243601/500000)⟩⟩, ⟨.polynomial 27, [13], ⟨13, true, (3569/10000)⟩⟩, ⟨.polynomial 28, [48], ⟨134, false, (427737/500000)⟩⟩, ⟨.polynomial 28, [8], ⟨145, false, (245397/1000000)⟩⟩]
def state58 : List Endpoint := [⟨145, false, (245397/1000000)⟩, ⟨134, false, (427737/500000)⟩, ⟨13, true, (3569/10000)⟩, ⟨123, true, (243601/500000)⟩, ⟨139, true, (469119/1000000)⟩, ⟨359, false, (260459/500000)⟩, ⟨135, true, (591981/1000000)⟩, ⟨349, false, (803879/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨145, false, (245397/1000000)⟩, ⟨134, false, (427737/500000)⟩, ⟨13, true, (3569/10000)⟩, ⟨123, true, (243601/500000)⟩, ⟨139, true, (469119/1000000)⟩, ⟨359, false, (260459/500000)⟩, ⟨135, true, (591981/1000000)⟩, ⟨349, false, (803879/1000000)⟩, ⟨349, true, (24741/50000)⟩, ⟨134, true, (754603/1000000)⟩, ⟨129, true, (374761/1000000)⟩, ⟨126, true, (572041/1000000)⟩, ⟨125, true, (545147/1000000)⟩, ⟨124, true, (355913/500000)⟩, ⟨234, true, (243601/500000)⟩, ⟨16, true, (404537/1000000)⟩, ⟨29, true, (342729/1000000)⟩, ⟨379, true, (131193/500000)⟩, ⟨469, true, (38483/250000)⟩, ⟨46, true, (133313/1000000)⟩, ⟨149, true, (19441/100000)⟩, ⟨369, true, (15493/62500)⟩, ⟨36, true, (313441/1000000)⟩, ⟨267, true, (311013/1000000)⟩, ⟨27, true, (156729/1000000)⟩, ⟨257, true, (14891/62500)⟩, ⟨256, true, (143783/500000)⟩, ⟨47, true, (51259/250000)⟩, ⟨37, true, (37413/125000)⟩, ⟨179, true, (113733/1000000)⟩, ⟨147, true, (39763/250000)⟩, ⟨127, true, (42007/250000)⟩, ⟨17, true, (125037/1000000)⟩, ⟨359, true, (288861/1000000)⟩, ⟨45, true, (244851/1000000)⟩, ⟨145, true, (72263/500000)⟩, ⟨236, true, (150601/500000)⟩, ⟨235, true, (93381/200000)⟩, ⟨136, true, (458673/1000000)⟩, ⟨59, true, (20297/62500)⟩, ⟨135, false, (721/1000)⟩, ⟨139, false, (17023476010697/25100000000000)⟩, ⟨129, false, (12632203/25100000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 26, 31, 34, 35, 37, 38, 42, 44, 45, 46, 47, 49, 50, 51, 52, 54, 58, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [47, 54, 19, 22, 39, 33, 50], ⟨569, true, (150681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [47, 18, 59, 29, 35, 56, 51], ⟨457, true, (10109/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 32, 34, 29, 41, 52, 51], ⟨579, true, (2218/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [47, 57, 60, 39, 6, 4], ⟨136, false, (54573/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [48, 58, 61, 40, 17, 13], ⟨146, true, (51659/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 59, 62, 41, 17, 11, 40], ⟨156, true, (264029/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [50, 60, 63, 42, 16, 10, 26], ⟨169, true, (258533/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [49, 36, 63, 38, 21, 16, 15], ⟨347, true, (269579/500000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (269579/500000)⟩, ⟨169, true, (258533/1000000)⟩, ⟨156, true, (264029/1000000)⟩, ⟨146, true, (51659/250000)⟩, ⟨136, false, (54573/100000)⟩, ⟨579, true, (2218/15625)⟩, ⟨457, true, (10109/62500)⟩, ⟨569, true, (150681/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [50, 37, 64, 39, 45, 14, 41], ⟨357, true, (385109/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [51, 38, 65, 40, 45, 47, 30], ⟨367, true, (298887/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [52, 39, 66, 41, 67, 5, 28], ⟨467, true, (67171/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [53, 40, 67, 42, 37, 5, 10], ⟨567, true, (633/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [13, 7, 50, 66, 26, 15], ⟨236, true, (314183/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [14, 8, 51, 67, 14], ⟨146, false, (303801/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 44, 66, 6, 15], ⟨347, false, (301711/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [0, 4, 5, 69, 0], ⟨346, false, (170193/1000000)⟩⟩]
def state60 : List Endpoint := [⟨346, false, (170193/1000000)⟩, ⟨347, false, (301711/500000)⟩, ⟨146, false, (303801/1000000)⟩, ⟨236, true, (314183/1000000)⟩, ⟨567, true, (633/3125)⟩, ⟨467, true, (67171/500000)⟩, ⟨367, true, (298887/1000000)⟩, ⟨357, true, (385109/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 64, 6, 68, 18, 31], ⟨17, true, (129759/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,4, true⟩, [13, 65, 7, 69, 31, 60, 74], ⟨247, false, (239443/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [14, 66, 8, 70, 21, 29], ⟨127, true, (180509/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [15, 67, 9, 71, 20, 3], ⟨347, false, (148227/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [16, 68, 10, 72, 60, 73], ⟨357, false, (91883/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,6, true⟩, [17, 69, 11, 73, 17], ⟨367, false, (35973/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,9, true⟩, [18, 70, 12, 74, 63, 43], ⟨379, false, (16193/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 71, 13, 75, 32, 18], ⟨147, true, (5119/31250)⟩⟩]
def state61 : List Endpoint := [⟨147, true, (5119/31250)⟩, ⟨379, false, (16193/40000)⟩, ⟨367, false, (35973/100000)⟩, ⟨357, false, (91883/200000)⟩, ⟨347, false, (148227/250000)⟩, ⟨127, true, (180509/1000000)⟩, ⟨247, false, (239443/500000)⟩, ⟨17, true, (129759/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨147, true, (5119/31250)⟩, ⟨379, false, (16193/40000)⟩, ⟨367, false, (35973/100000)⟩, ⟨357, false, (91883/200000)⟩, ⟨347, false, (148227/250000)⟩, ⟨127, true, (180509/1000000)⟩, ⟨247, false, (239443/500000)⟩, ⟨17, true, (129759/1000000)⟩, ⟨146, false, (303801/1000000)⟩, ⟨236, true, (314183/1000000)⟩, ⟨567, true, (633/3125)⟩, ⟨467, true, (67171/500000)⟩, ⟨367, true, (298887/1000000)⟩, ⟨357, true, (385109/1000000)⟩, ⟨347, true, (269579/500000)⟩, ⟨169, true, (258533/1000000)⟩, ⟨156, true, (264029/1000000)⟩, ⟨136, false, (54573/100000)⟩, ⟨579, true, (2218/15625)⟩, ⟨457, true, (10109/62500)⟩, ⟨145, false, (245397/1000000)⟩, ⟨134, false, (427737/500000)⟩, ⟨123, true, (243601/500000)⟩, ⟨139, true, (469119/1000000)⟩, ⟨359, false, (260459/500000)⟩, ⟨135, true, (591981/1000000)⟩, ⟨349, false, (803879/1000000)⟩, ⟨349, true, (24741/50000)⟩, ⟨29, true, (342729/1000000)⟩, ⟨379, true, (131193/500000)⟩, ⟨149, true, (19441/100000)⟩, ⟨267, true, (311013/1000000)⟩, ⟨27, true, (156729/1000000)⟩, ⟨257, true, (14891/62500)⟩, ⟨47, true, (51259/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 40, 41, 44, 47, 48, 49, 51, 64, 67, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 38, 12, 42, 25, 16], ⟨157, true, (36469/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [18, 39, 13, 43, 24, 16], ⟨179, true, (62001/500000)⟩⟩, ⟨.polynomial 32, [50, 9, 1], ⟨15, true, (73727/200000)⟩⟩, ⟨.polynomial 33, [51, 50, 21], ⟨59, true, (20497/62500)⟩⟩, ⟨.polynomial 34, [13, 50, 47], ⟨234, true, (500183/1000000)⟩⟩, ⟨.polynomial 65, [38, 10, 4], ⟨125, true, (564641/1000000)⟩⟩, ⟨.polynomial 66, [11, 37, 44], ⟨126, true, (292261/500000)⟩⟩, ⟨.polynomial 75, [21, 49, 7], ⟨134, true, (397983/500000)⟩⟩]
def state62 : List Endpoint := [⟨134, true, (397983/500000)⟩, ⟨126, true, (292261/500000)⟩, ⟨125, true, (564641/1000000)⟩, ⟨234, true, (500183/1000000)⟩, ⟨59, true, (20497/62500)⟩, ⟨15, true, (73727/200000)⟩, ⟨179, true, (62001/500000)⟩, ⟨157, true, (36469/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 76, [21, 50, 7], ⟨135, true, (124797/200000)⟩⟩, ⟨.polynomial 77, [51, 38, 7], ⟨139, true, (119847/250000)⟩⟩, ⟨.polynomial 2, [60, 6, 38, 59, 47], ⟨25, true, (260307/1000000)⟩⟩, ⟨.polynomial 36, [6, 2, 33, 55, 32], ⟨235, true, (32733/62500)⟩⟩, ⟨.polynomial 38, [7, 54, 34, 26, 33], ⟨237, true, (45179/125000)⟩⟩, ⟨.polynomial 84, [8, 3, 35, 40, 34], ⟨239, true, (35131/62500)⟩⟩, ⟨.polynomial 57, [58, 44, 6, 54, 34], ⟨349, true, (130671/250000)⟩⟩, ⟨.polynomial 57, [59, 45, 7, 55, 41], ⟨145, true, (159557/1000000)⟩⟩]
def state63 : List Endpoint := [⟨145, true, (159557/1000000)⟩, ⟨349, true, (130671/250000)⟩, ⟨239, true, (35131/62500)⟩, ⟨237, true, (45179/125000)⟩, ⟨235, true, (32733/62500)⟩, ⟨25, true, (260307/1000000)⟩, ⟨139, true, (119847/250000)⟩, ⟨135, true, (124797/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 9, [65, 56, 12, 60, 40], ⟨45, true, (272471/1000000)⟩⟩, ⟨.polynomial 67, [5, 1, 11, 61, 52], ⟨245, true, (66879/200000)⟩⟩, ⟨.polynomial 40, [62, 57, 9, 58, 38], ⟨359, true, (342211/1000000)⟩⟩, ⟨.polynomial 40, [63, 58, 10, 59, 43], ⟨145, true, (16121/100000)⟩⟩, ⟨.polynomial 68, [42, 58, 13, 62, 37], ⟨127, true, (45659/250000)⟩⟩, ⟨.polynomial 91, [53, 35, 55, 8, 27], ⟨37, true, (165601/500000)⟩⟩, ⟨.polynomial 103, [0, 67, 69, 9, 23], ⟨27, true, (79559/500000)⟩⟩, ⟨.polynomial 92, [1, 42, 71, 37, 26], ⟨47, true, (225747/1000000)⟩⟩]
def state64 : List Endpoint := [⟨47, true, (225747/1000000)⟩, ⟨27, true, (79559/500000)⟩, ⟨37, true, (165601/500000)⟩, ⟨127, true, (45659/250000)⟩, ⟨145, true, (16121/100000)⟩, ⟨359, true, (342211/1000000)⟩, ⟨245, true, (66879/200000)⟩, ⟨45, true, (272471/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 104, [2, 34, 72, 36, 27], ⟨67, true, (206533/1000000)⟩⟩, ⟨.polynomial 105, [3, 63, 0, 67, 27], ⟨17, true, (139019/1000000)⟩⟩, ⟨.polynomial 106, [13, 45, 59, 40, 32], ⟨357, true, (97579/250000)⟩⟩, ⟨.polynomial 106, [33, 30, 14, 46, 41], ⟨257, false, (299631/1000000)⟩⟩, ⟨.polynomial 107, [15, 46, 73, 1, 0], ⟨379, true, (292377/1000000)⟩⟩, ⟨.polynomial 108, [43, 67, 71, 40, 31], ⟨147, true, (87059/500000)⟩⟩, ⟨.polynomial 109, [3, 68, 72, 40, 32], ⟨157, true, (76637/500000)⟩⟩, ⟨.polynomial 86, [59, 12, 27, 17, 68], ⟨259, true, (362873/1000000)⟩⟩]
def state65 : List Endpoint := [⟨259, true, (362873/1000000)⟩, ⟨157, true, (76637/500000)⟩, ⟨147, true, (87059/500000)⟩, ⟨379, true, (292377/1000000)⟩, ⟨257, false, (299631/1000000)⟩, ⟨357, true, (97579/250000)⟩, ⟨17, true, (139019/1000000)⟩, ⟨67, true, (206533/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨259, true, (362873/1000000)⟩, ⟨157, true, (76637/500000)⟩, ⟨147, true, (87059/500000)⟩, ⟨379, true, (292377/1000000)⟩, ⟨257, false, (299631/1000000)⟩, ⟨17, true, (139019/1000000)⟩, ⟨47, true, (225747/1000000)⟩, ⟨27, true, (79559/500000)⟩, ⟨127, true, (45659/250000)⟩, ⟨145, true, (16121/100000)⟩, ⟨359, true, (342211/1000000)⟩, ⟨245, true, (66879/200000)⟩, ⟨45, true, (272471/1000000)⟩, ⟨349, true, (130671/250000)⟩, ⟨237, true, (45179/125000)⟩, ⟨25, true, (260307/1000000)⟩, ⟨134, true, (397983/500000)⟩, ⟨234, true, (500183/1000000)⟩, ⟨59, true, (20497/62500)⟩, ⟨15, true, (73727/200000)⟩, ⟨357, false, (91883/200000)⟩, ⟨347, false, (148227/250000)⟩, ⟨247, false, (239443/500000)⟩, ⟨146, false, (303801/1000000)⟩, ⟨347, true, (269579/500000)⟩, ⟨457, true, (10109/62500)⟩, ⟨123, true, (243601/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (5236745409/6300100000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 14, 15, 17, 19, 21, 24, 27, 28, 29, 35, 36, 38, 40, 46, 51, 54, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 110, [18, 3, 38, 10, 29], ⟨579, true, (153643/1000000)⟩⟩, ⟨.polynomial 111, [18, 20, 17, 16, 27, 13, 29], ⟨35, true, (598211/1000000)⟩⟩, ⟨.polynomial 59, [19, 7, 18, 9, 28, 8, 30], ⟨37, true, (174657/500000)⟩⟩, ⟨.polynomial 94, [38, 8, 12, 0, 19, 42, 30], ⟨47, true, (29321/125000)⟩⟩, ⟨.polynomial 43, [33, 8, 2, 40, 14, 11, 18], ⟨59, false, (192253/500000)⟩⟩, ⟨.polynomial 43, [3, 41, 15, 12, 23, 19, 34], ⟨257, true, (1719/6250)⟩⟩, ⟨.polynomial 112, [7, 23, 14, 41, 0, 22, 27], ⟨125, true, (3653/6250)⟩⟩, ⟨.polynomial 69, [29, 34, 18, 40, 1, 23, 33], ⟨457, false, (48879/250000)⟩⟩]
def state66 : List Endpoint := [⟨457, false, (48879/250000)⟩, ⟨125, true, (3653/6250)⟩, ⟨257, true, (1719/6250)⟩, ⟨59, false, (192253/500000)⟩, ⟨47, true, (29321/125000)⟩, ⟨37, true, (174657/500000)⟩, ⟨35, true, (598211/1000000)⟩, ⟨579, true, (153643/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 69, [30, 35, 19, 41, 33, 34, 24], ⟨257, false, (9241/31250)⟩⟩, ⟨.polynomial 69, [20, 42, 34, 35, 3, 25, 31], ⟨135, true, (686641/1000000)⟩⟩, ⟨.polynomial 98, [9, 36, 46, 0, 10, 43, 1], ⟨139, true, (291601/500000)⟩⟩, ⟨.polynomial 113, [40, 3, 8, 42, 49, 46, 14], ⟨45, false, (355989/1000000)⟩⟩, ⟨.polynomial 113, [9, 43, 15, 24, 50, 47, 41], ⟨457, true, (166139/1000000)⟩⟩, ⟨.polynomial 114, [3, 50, 6, 47, 39, 45, 36], ⟨235, true, (26913/50000)⟩⟩, ⟨.polynomial 48, [44, 38, 3, 1, 24, 16, 41], ⟨479, true, (286573/1000000)⟩⟩, ⟨.polynomial 115, [1, 0, 9, 28, 29, 46, 35], ⟨249, true, (721837/1000000)⟩⟩]
def state67 : List Endpoint := [⟨249, true, (721837/1000000)⟩, ⟨479, true, (286573/1000000)⟩, ⟨235, true, (26913/50000)⟩, ⟨457, true, (166139/1000000)⟩, ⟨45, false, (355989/1000000)⟩, ⟨139, true, (291601/500000)⟩, ⟨135, true, (686641/1000000)⟩, ⟨257, false, (9241/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨249, true, (721837/1000000)⟩, ⟨45, false, (355989/1000000)⟩, ⟨59, false, (192253/500000)⟩, ⟨47, true, (29321/125000)⟩, ⟨247, false, (239443/500000)⟩, ⟨459, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 4, 11, 12, 38, 47, 52, 54] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 116, [1, 2, 5], ⟨49, false, (129499/200000)⟩⟩, ⟨.polynomial 53, [4, 0, 8], ⟨479, false, (319927/1000000)⟩⟩, ⟨.polynomial 117, [2, 8, 0], ⟨247, true, (49491/100000)⟩⟩]
def state68 : List Endpoint := [⟨247, true, (49491/100000)⟩, ⟨479, false, (319927/1000000)⟩, ⟨49, false, (129499/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  exact false_of_endpoints (index := areaIndex (2,4,7))
    (l := 0) (u := 7) (low := (49491/100000)) (high := (239443/500000))
    hstate68 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmmm
