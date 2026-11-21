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

/-! The scalar contradiction of the RE/HA route Rmpmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmpmm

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

def facts : List SFact := [Bracket.fact (6,9,3) true, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨136, false, (1013386350526607/1575025000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51972856237/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (163350644150421/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨125, true, (87649355849579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (279/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨34, true, (8794756934291/25100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,6) false (1013386350526607/1575025000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (51972856237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51972856237/63001000000))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11028143763/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11028143763/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11028143763/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11028143763/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 6 2 3 5 9
def clause : Clause := [[(1,[235, 469]), (-1,[359, 246]), (-1,[259, 346]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.2
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 35, 28], ⟨346, false, (136413/500000)⟩⟩, ⟨.polynomial 1, [4, 39, 35], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [62, 53, 61, 59, 14], ⟨37, true, (57867/500000)⟩⟩, ⟨.polynomial 3, [64, 38, 63, 41, 7], ⟨36, true, (90473/500000)⟩⟩, ⟨.polynomial 4, [54, 33, 51, 44, 7], ⟨245, true, (26433/125000)⟩⟩, ⟨.polynomial 5, [52, 43, 51, 44, 16], ⟨146, true, (87/500)⟩⟩, ⟨.polynomial 6, [66, 34, 64, 41, 10], ⟨56, true, (145127/1000000)⟩⟩, ⟨.polynomial 7, [67, 34, 63, 47, 24], ⟨359, true, (49277/250000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (49277/250000)⟩, ⟨56, true, (145127/1000000)⟩, ⟨146, true, (87/500)⟩, ⟨245, true, (26433/125000)⟩, ⟨36, true, (90473/500000)⟩, ⟨37, true, (57867/500000)⟩, ⟨146, false, (100899/200000)⟩, ⟨346, false, (136413/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 33, 65, 44, 21], ⟨357, true, (76339/500000)⟩⟩, ⟨.polynomial 9, [45, 3, 43, 38, 12], ⟨156, true, (73373/500000)⟩⟩, ⟨.polynomial 10, [49, 34, 42, 39, 11], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [50, 33, 44, 5, 11], ⟨147, true, (62731/500000)⟩⟩, ⟨.polynomial 12, [48, 34, 45, 2, 12], ⟨157, true, (99433/1000000)⟩⟩, ⟨.polynomial 13, [59, 47, 56, 51, 11], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [44, 80, 55, 74, 62, 71, 26], ⟨237, true, (351/2500)⟩⟩, ⟨.polynomial 15, [49, 72, 37, 75, 48, 8, 28], ⟨367, true, (17023/125000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (17023/125000)⟩, ⟨237, true, (351/2500)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (99433/1000000)⟩, ⟨147, true, (62731/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨156, true, (73373/500000)⟩, ⟨357, true, (76339/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [56, 71, 45, 13, 55, 73, 17], ⟨47, true, (119547/1000000)⟩⟩, ⟨.polynomial 17, [57, 60, 46, 3, 53, 63, 20], ⟨256, true, (40181/250000)⟩⟩, ⟨.polynomial 18, [78, 59, 9, 80, 75, 66, 23], ⟨37, true, (120297/1000000)⟩⟩, ⟨.polynomial 19, [85, 7, 76, 66, 82, 48, 35], ⟨257, true, (6951/62500)⟩⟩, ⟨.polynomial 20, [80, 8, 77, 59, 1, 49, 36], ⟨357, true, (6119/31250)⟩⟩, ⟨.polynomial 21, [89, 49, 81, 67, 87, 59, 31], ⟨46, true, (12511/125000)⟩⟩, ⟨.polynomial 22, [14, 68, 66, 60, 70, 50, 32], ⟨469, true, (93261/1000000)⟩⟩, ⟨.polynomial 23, [63, 44, 52, 53, 62, 46, 24], ⟨479, true, (14543/125000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (14543/125000)⟩, ⟨469, true, (93261/1000000)⟩, ⟨46, true, (12511/125000)⟩, ⟨357, true, (6119/31250)⟩, ⟨257, true, (6951/62500)⟩, ⟨37, true, (120297/1000000)⟩, ⟨256, true, (40181/250000)⟩, ⟨47, true, (119547/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [7, 79, 12], ⟨14, true, (338009/1000000)⟩⟩, ⟨.polynomial 25, [8, 76, 1], ⟨49, true, (328891/1000000)⟩⟩, ⟨.polynomial 26, [83, 81, 13], ⟨15, true, (285433/1000000)⟩⟩, ⟨.polynomial 27, [13, 73, 65], ⟨234, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [13, 69, 58], ⟨239, true, (204/625)⟩⟩, ⟨.polynomial 29, [9, 70, 52], ⟨259, true, (4644/15625)⟩⟩, ⟨.polynomial 30, [63, 14, 52], ⟨136, true, (40273/125000)⟩⟩, ⟨.polynomial 31, [3], ⟨123, true, (288863/1000000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (288863/1000000)⟩, ⟨136, true, (40273/125000)⟩, ⟨259, true, (4644/15625)⟩, ⟨239, true, (204/625)⟩, ⟨234, true, (288863/1000000)⟩, ⟨15, true, (285433/1000000)⟩, ⟨49, true, (328891/1000000)⟩, ⟨14, true, (338009/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5], ⟨13, true, (285433/1000000)⟩⟩, ⟨.polynomial 33, [72], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 34, [74], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [54, 73, 13, 31, 53, 51], ⟨16, false, (656979/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 62, 88, 14, 104, 8, 85], ⟨236, true, (11719/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [51, 13, 88, 20, 105, 9, 8], ⟨237, true, (148903/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 25, 93, 95, 105, 33, 85], ⟨247, true, (5793/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 26, 94, 96, 103, 21, 82], ⟨267, true, (8047/62500)⟩⟩]
def state4 : List Endpoint := [⟨267, true, (8047/62500)⟩, ⟨247, true, (5793/25000)⟩, ⟨237, true, (148903/1000000)⟩, ⟨236, true, (11719/100000)⟩, ⟨16, false, (656979/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (285433/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨267, true, (8047/62500)⟩, ⟨247, true, (5793/25000)⟩, ⟨237, true, (148903/1000000)⟩, ⟨236, true, (11719/100000)⟩, ⟨16, false, (656979/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (285433/1000000)⟩, ⟨123, true, (288863/1000000)⟩, ⟨136, true, (40273/125000)⟩, ⟨259, true, (4644/15625)⟩, ⟨234, true, (288863/1000000)⟩, ⟨49, true, (328891/1000000)⟩, ⟨14, true, (338009/1000000)⟩, ⟨469, true, (93261/1000000)⟩, ⟨46, true, (12511/125000)⟩, ⟨357, true, (6119/31250)⟩, ⟨47, true, (119547/1000000)⟩, ⟨157, true, (99433/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (49277/250000)⟩, ⟨146, true, (87/500)⟩, ⟨245, true, (26433/125000)⟩, ⟨36, true, (90473/500000)⟩, ⟨346, false, (136413/500000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (87649355849579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 23, 27, 29, 32, 34, 35, 36, 39, 42, 43, 44, 46, 47, 48, 49, 51, 53, 56, 58, 60, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 85, 86, 87, 89, 91, 93, 94, 95, 97, 98, 100, 105, 106, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [33, 18, 62, 63, 23, 48, 9], ⟨367, true, (8659/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [34, 19, 63, 64, 16, 43, 22], ⟨467, true, (105481/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [6, 40, 62, 64, 14, 21, 16], ⟨479, true, (129403/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [35, 54, 59, 6, 70, 68, 67], ⟨56, true, (56453/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [36, 55, 60, 7, 35, 33], ⟨126, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [37, 56, 61, 8, 13, 31], ⟨136, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [38, 57, 62, 9, 61, 55, 49], ⟨156, true, (214163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [39, 58, 63, 10, 17, 27, 48], ⟨569, true, (68223/500000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (68223/500000)⟩, ⟨156, true, (214163/1000000)⟩, ⟨136, false, (23551/40000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨56, true, (56453/250000)⟩, ⟨479, true, (129403/1000000)⟩, ⟨467, true, (105481/1000000)⟩, ⟨367, true, (8659/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [38, 52, 61, 10, 30, 60, 49], ⟨457, true, (130603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [37, 6, 62, 10, 75, 22, 70], ⟨17, true, (29749/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [5, 48, 10, 64, 20, 49, 2], ⟨579, true, (124879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [37, 32, 20, 62, 22, 19], ⟨236, true, (13683/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 30, 59, 28, 81, 79, 78], ⟨27, true, (103583/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [7, 51, 12, 60, 62, 6], ⟨157, true, (119309/1000000)⟩⟩, ⟨.polynomial 35, [12, 52], ⟨134, true, (705331/1000000)⟩⟩, ⟨.polynomial 36, [78, 5, 1], ⟨15, true, (66261/200000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (66261/200000)⟩, ⟨134, true, (705331/1000000)⟩, ⟨157, true, (119309/1000000)⟩, ⟨27, true, (103583/1000000)⟩, ⟨236, true, (13683/100000)⟩, ⟨579, true, (124879/1000000)⟩, ⟨17, true, (29749/250000)⟩, ⟨457, true, (130603/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [79, 75, 5], ⟨59, true, (310879/1000000)⟩⟩, ⟨.polynomial 38, [5, 73, 68], ⟨234, true, (32283/100000)⟩⟩, ⟨.polynomial 39, [65, 17, 56], ⟨136, true, (5071/15625)⟩⟩, ⟨.polynomial 40, [1, 0, 27, 70, 45], ⟨236, true, (30037/200000)⟩⟩, ⟨.polynomial 4, [2, 63, 77, 72, 46], ⟨245, true, (217641/1000000)⟩⟩, ⟨.polynomial 5, [78, 72, 77, 6, 53], ⟨146, true, (175597/1000000)⟩⟩, ⟨.polynomial 41, [87, 65, 6, 74, 27], ⟨45, true, (110551/500000)⟩⟩, ⟨.polynomial 42, [75, 62, 72, 64, 29], ⟨359, true, (62317/250000)⟩⟩]
def state7 : List Endpoint := [⟨359, true, (62317/250000)⟩, ⟨45, true, (110551/500000)⟩, ⟨146, true, (175597/1000000)⟩, ⟨245, true, (217641/1000000)⟩, ⟨236, true, (30037/200000)⟩, ⟨136, true, (5071/15625)⟩, ⟨234, true, (32283/100000)⟩, ⟨59, true, (310879/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [9, 63, 70, 67, 29], ⟨149, true, (138771/1000000)⟩⟩, ⟨.polynomial 11, [10, 63, 72, 3, 19], ⟨147, true, (139147/1000000)⟩⟩, ⟨.polynomial 15, [7, 89, 64, 91, 73, 22, 59], ⟨367, true, (153971/1000000)⟩⟩, ⟨.polynomial 43, [9, 17, 12, 14, 35, 44, 56], ⟨37, true, (83291/500000)⟩⟩, ⟨.polynomial 44, [5, 75, 19, 35, 91, 13, 33], ⟨47, true, (85601/500000)⟩⟩, ⟨.polynomial 19, [96, 3, 92, 86, 16, 72, 63], ⟨257, true, (116133/1000000)⟩⟩, ⟨.polynomial 20, [95, 4, 93, 15, 2, 73, 64], ⟨357, true, (42931/200000)⟩⟩, ⟨.polynomial 23, [83, 68, 74, 75, 16, 20, 36], ⟨479, true, (174083/1000000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (174083/1000000)⟩, ⟨357, true, (42931/200000)⟩, ⟨257, true, (116133/1000000)⟩, ⟨47, true, (85601/500000)⟩, ⟨37, true, (83291/500000)⟩, ⟨367, true, (153971/1000000)⟩, ⟨147, true, (139147/1000000)⟩, ⟨149, true, (138771/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨479, true, (174083/1000000)⟩, ⟨357, true, (42931/200000)⟩, ⟨257, true, (116133/1000000)⟩, ⟨47, true, (85601/500000)⟩, ⟨367, true, (153971/1000000)⟩, ⟨147, true, (139147/1000000)⟩, ⟨149, true, (138771/1000000)⟩, ⟨359, true, (62317/250000)⟩, ⟨45, true, (110551/500000)⟩, ⟨146, true, (175597/1000000)⟩, ⟨245, true, (217641/1000000)⟩, ⟨236, true, (30037/200000)⟩, ⟨59, true, (310879/1000000)⟩, ⟨15, true, (66261/200000)⟩, ⟨134, true, (705331/1000000)⟩, ⟨157, true, (119309/1000000)⟩, ⟨27, true, (103583/1000000)⟩, ⟨579, true, (124879/1000000)⟩, ⟨17, true, (29749/250000)⟩, ⟨457, true, (130603/1000000)⟩, ⟨156, true, (214163/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (12511/125000)⟩, ⟨346, false, (136413/500000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (87649355849579/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 22, 23, 25, 37, 47, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 95, 97, 98, 99, 100, 101] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [3, 18, 5], ⟨14, true, (85869/200000)⟩⟩, ⟨.polynomial 27, [12, 54, 50], ⟨234, true, (67237/200000)⟩⟩, ⟨.polynomial 29, [4, 53, 19], ⟨259, true, (83503/250000)⟩⟩, ⟨.polynomial 30, [48, 7, 39], ⟨136, true, (339971/1000000)⟩⟩, ⟨.polynomial 31, [2], ⟨123, true, (67237/200000)⟩⟩, ⟨.polynomial 32, [18], ⟨13, true, (66261/200000)⟩⟩, ⟨.polynomial 33, [20], ⟨145, false, (294669/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [39, 12, 25, 10, 70, 5, 2], ⟨237, true, (93361/500000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (93361/500000)⟩, ⟨145, false, (294669/1000000)⟩, ⟨13, true, (66261/200000)⟩, ⟨123, true, (67237/200000)⟩, ⟨136, true, (339971/1000000)⟩, ⟨259, true, (83503/250000)⟩, ⟨234, true, (67237/200000)⟩, ⟨14, true, (85869/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [40, 13, 26, 11, 20, 47, 45], ⟨579, true, (66631/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [40, 24, 27, 67, 71, 19, 63], ⟨247, true, (58567/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [41, 25, 28, 68, 32, 50, 19], ⟨467, true, (331/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 60, 64, 22, 72, 70, 19], ⟨56, true, (237281/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [42, 61, 65, 23, 7, 37], ⟨136, false, (291053/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 62, 66, 24, 15, 14, 32], ⟨567, true, (33327/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [44, 63, 67, 25, 11, 21, 53], ⟨569, true, (148981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [44, 57, 66, 7, 25, 65, 54], ⟨457, true, (65683/500000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (65683/500000)⟩, ⟨569, true, (148981/1000000)⟩, ⟨567, true, (33327/250000)⟩, ⟨136, false, (291053/500000)⟩, ⟨56, true, (237281/1000000)⟩, ⟨467, true, (331/3125)⟩, ⟨247, true, (58567/250000)⟩, ⟨579, true, (66631/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 16, 67, 6, 76, 15, 73], ⟨17, true, (128687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [43, 57, 63, 66, 12, 71, 69], ⟨126, true, (380301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [43, 27, 14, 67, 51, 50], ⟨16, false, (327231/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [44, 28, 15, 68, 17, 14], ⟨236, true, (41517/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 56, 24, 65, 15, 2], ⟨127, true, (114469/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 57, 25, 66, 68, 41], ⟨157, true, (30169/250000)⟩⟩, ⟨.polynomial 35, [11, 58], ⟨134, true, (70577/100000)⟩⟩, ⟨.polynomial 36, [81, 6, 1], ⟨15, true, (342363/1000000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (342363/1000000)⟩, ⟨134, true, (70577/100000)⟩, ⟨157, true, (30169/250000)⟩, ⟨127, true, (114469/1000000)⟩, ⟨236, true, (41517/250000)⟩, ⟨16, false, (327231/500000)⟩, ⟨126, true, (380301/1000000)⟩, ⟨17, true, (128687/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [82, 80, 15], ⟨59, true, (159631/500000)⟩⟩, ⟨.polynomial 38, [5, 78, 74], ⟨234, true, (88017/250000)⟩⟩, ⟨.polynomial 40, [0, 22, 21, 75, 51], ⟨236, true, (172229/1000000)⟩⟩, ⟨.polynomial 4, [1, 68, 81, 77, 52], ⟨245, true, (693/3125)⟩⟩, ⟨.polynomial 5, [82, 77, 81, 5, 58], ⟨146, true, (175659/1000000)⟩⟩, ⟨.polynomial 45, [79, 35, 6, 68, 53], ⟨145, true, (2531/20000)⟩⟩, ⟨.polynomial 41, [89, 0, 6, 80, 51], ⟨45, true, (227671/1000000)⟩⟩, ⟨.polynomial 42, [81, 68, 78, 70, 24], ⟨359, true, (258853/1000000)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (258853/1000000)⟩, ⟨45, true, (227671/1000000)⟩, ⟨145, true, (2531/20000)⟩, ⟨146, true, (175659/1000000)⟩, ⟨245, true, (693/3125)⟩, ⟨236, true, (172229/1000000)⟩, ⟨234, true, (88017/250000)⟩, ⟨59, true, (159631/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨359, true, (258853/1000000)⟩, ⟨45, true, (227671/1000000)⟩, ⟨145, true, (2531/20000)⟩, ⟨146, true, (175659/1000000)⟩, ⟨245, true, (693/3125)⟩, ⟨236, true, (172229/1000000)⟩, ⟨234, true, (88017/250000)⟩, ⟨59, true, (159631/500000)⟩, ⟨15, true, (342363/1000000)⟩, ⟨134, true, (70577/100000)⟩, ⟨157, true, (30169/250000)⟩, ⟨127, true, (114469/1000000)⟩, ⟨16, false, (327231/500000)⟩, ⟨17, true, (128687/1000000)⟩, ⟨457, true, (65683/500000)⟩, ⟨569, true, (148981/1000000)⟩, ⟨567, true, (33327/250000)⟩, ⟨136, false, (291053/500000)⟩, ⟨56, true, (237281/1000000)⟩, ⟨579, true, (66631/500000)⟩, ⟨13, true, (66261/200000)⟩, ⟨123, true, (67237/200000)⟩, ⟨136, true, (339971/1000000)⟩, ⟨47, true, (85601/500000)⟩, ⟨27, true, (103583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (12511/125000)⟩, ⟨346, false, (136413/500000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 23, 26, 27, 28, 35, 48, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [9, 39, 45, 2, 25], ⟨149, true, (28001/200000)⟩⟩, ⟨.polynomial 11, [10, 39, 47, 4, 18], ⟨147, true, (140821/1000000)⟩⟩, ⟨.polynomial 15, [24, 60, 40, 61, 48, 20, 35], ⟨367, true, (157761/1000000)⟩⟩, ⟨.polynomial 43, [9, 16, 12, 27, 24, 26, 34], ⟨37, true, (200763/1000000)⟩⟩, ⟨.polynomial 44, [5, 50, 18, 24, 62, 13, 29], ⟨47, true, (36153/200000)⟩⟩, ⟨.polynomial 46, [23, 51, 21, 25, 63, 27, 30], ⟨67, true, (67857/500000)⟩⟩, ⟨.polynomial 19, [67, 4, 64, 60, 30, 8, 40], ⟨257, true, (116941/1000000)⟩⟩, ⟨.polynomial 20, [66, 5, 65, 16, 3, 9, 41], ⟨357, true, (222333/1000000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (222333/1000000)⟩, ⟨257, true, (116941/1000000)⟩, ⟨67, true, (67857/500000)⟩, ⟨47, true, (36153/200000)⟩, ⟨37, true, (200763/1000000)⟩, ⟨367, true, (157761/1000000)⟩, ⟨147, true, (140821/1000000)⟩, ⟨149, true, (28001/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [59, 45, 10, 51, 17, 27, 33], ⟨479, true, (182757/1000000)⟩⟩, ⟨.polynomial 24, [4, 22, 7], ⟨14, true, (450273/1000000)⟩⟩, ⟨.polynomial 27, [15, 63, 60], ⟨234, true, (358229/1000000)⟩⟩, ⟨.polynomial 47, [4, 22, 21], ⟨125, true, (176043/500000)⟩⟩, ⟨.polynomial 29, [5, 64, 31], ⟨259, true, (343203/1000000)⟩⟩, ⟨.polynomial 30, [59, 10, 51], ⟨136, true, (343761/1000000)⟩⟩, ⟨.polynomial 31, [3], ⟨123, true, (358229/1000000)⟩⟩, ⟨.polynomial 32, [23], ⟨13, true, (342363/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (342363/1000000)⟩, ⟨123, true, (358229/1000000)⟩, ⟨136, true, (343761/1000000)⟩, ⟨259, true, (343203/1000000)⟩, ⟨125, true, (176043/500000)⟩, ⟨234, true, (358229/1000000)⟩, ⟨14, true, (450273/1000000)⟩, ⟨479, true, (182757/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [18], ⟨134, false, (17469/20000)⟩⟩, ⟨.polynomial 33, [26], ⟨145, false, (29423/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 28, 31, 76, 80, 22, 72], ⟨247, true, (235697/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 29, 32, 77, 45, 61, 22], ⟨467, true, (105943/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [32, 58, 14, 33, 27, 59, 35], ⟨579, true, (136159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [53, 71, 74, 26, 82, 80, 22], ⟨56, true, (120267/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [54, 72, 75, 27, 7, 5], ⟨136, false, (288407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [55, 73, 76, 28, 11, 71, 25], ⟨156, true, (43351/200000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (43351/200000)⟩, ⟨136, false, (288407/500000)⟩, ⟨56, true, (120267/500000)⟩, ⟨579, true, (136159/1000000)⟩, ⟨467, true, (105943/1000000)⟩, ⟨247, true, (235697/1000000)⟩, ⟨145, false, (29423/100000)⟩, ⟨134, false, (17469/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 74, 77, 29, 17, 16, 38], ⟨567, true, (33889/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [57, 75, 78, 30, 12, 25, 66], ⟨569, true, (151627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [56, 17, 78, 7, 86, 16, 83], ⟨17, true, (32727/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [56, 69, 74, 77, 12, 81, 15], ⟨126, true, (195793/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [11, 31, 14, 78, 63, 62], ⟨16, false, (20441/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [12, 32, 15, 79, 18, 14], ⟨236, true, (179129/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 68, 27, 76, 15, 2], ⟨127, true, (120893/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [8, 69, 28, 77, 82, 33, 73], ⟨457, true, (33041/250000)⟩⟩]
def state16 : List Endpoint := [⟨457, true, (33041/250000)⟩, ⟨127, true, (120893/1000000)⟩, ⟨236, true, (179129/1000000)⟩, ⟨16, false, (20441/31250)⟩, ⟨126, true, (195793/500000)⟩, ⟨17, true, (32727/250000)⟩, ⟨569, true, (151627/1000000)⟩, ⟨567, true, (33889/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨457, true, (33041/250000)⟩, ⟨127, true, (120893/1000000)⟩, ⟨236, true, (179129/1000000)⟩, ⟨16, false, (20441/31250)⟩, ⟨17, true, (32727/250000)⟩, ⟨569, true, (151627/1000000)⟩, ⟨567, true, (33889/250000)⟩, ⟨156, true, (43351/200000)⟩, ⟨136, false, (288407/500000)⟩, ⟨56, true, (120267/500000)⟩, ⟨579, true, (136159/1000000)⟩, ⟨467, true, (105943/1000000)⟩, ⟨145, false, (29423/100000)⟩, ⟨134, false, (17469/20000)⟩, ⟨13, true, (342363/1000000)⟩, ⟨123, true, (358229/1000000)⟩, ⟨136, true, (343761/1000000)⟩, ⟨47, true, (36153/200000)⟩, ⟨367, true, (157761/1000000)⟩, ⟨149, true, (28001/200000)⟩, ⟨145, true, (2531/20000)⟩, ⟨27, true, (103583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (12511/125000)⟩, ⟨346, false, (136413/500000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 27, 29, 31, 34, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 35, 18, 43, 45, 7], ⟨157, true, (122201/1000000)⟩⟩, ⟨.polynomial 35, [12, 36], ⟨134, true, (705793/1000000)⟩⟩, ⟨.polynomial 36, [57, 6, 1], ⟨15, true, (346109/1000000)⟩⟩, ⟨.polynomial 37, [58, 56, 13], ⟨59, true, (322159/1000000)⟩⟩, ⟨.polynomial 38, [6, 54, 51], ⟨234, true, (365129/1000000)⟩⟩, ⟨.polynomial 40, [0, 21, 20, 52, 18], ⟨236, true, (45461/250000)⟩⟩, ⟨.polynomial 4, [1, 26, 57, 54, 19], ⟨245, true, (225653/1000000)⟩⟩, ⟨.polynomial 5, [58, 54, 57, 5, 36], ⟨146, true, (87831/500000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (87831/500000)⟩, ⟨245, true, (225653/1000000)⟩, ⟨236, true, (45461/250000)⟩, ⟨234, true, (365129/1000000)⟩, ⟨59, true, (322159/1000000)⟩, ⟨15, true, (346109/1000000)⟩, ⟨134, true, (705793/1000000)⟩, ⟨157, true, (122201/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [56, 27, 6, 46, 33], ⟨145, true, (12697/100000)⟩⟩, ⟨.polynomial 41, [65, 0, 6, 57, 31], ⟨45, true, (229437/1000000)⟩⟩, ⟨.polynomial 42, [58, 46, 55, 48, 22], ⟨359, true, (6481/25000)⟩⟩, ⟨.polynomial 10, [9, 47, 53, 2, 33], ⟨149, true, (140171/1000000)⟩⟩, ⟨.polynomial 11, [10, 47, 55, 4, 20], ⟨147, true, (142117/1000000)⟩⟩, ⟨.polynomial 15, [29, 68, 48, 69, 56, 22, 43], ⟨367, true, (79377/500000)⟩⟩, ⟨.polynomial 43, [9, 18, 12, 35, 29, 31, 42], ⟨37, true, (211823/1000000)⟩⟩, ⟨.polynomial 44, [5, 58, 15, 29, 70, 13, 37], ⟨47, true, (18339/100000)⟩⟩]
def state18 : List Endpoint := [⟨47, true, (18339/100000)⟩, ⟨37, true, (211823/1000000)⟩, ⟨367, true, (79377/500000)⟩, ⟨147, true, (142117/1000000)⟩, ⟨149, true, (140171/1000000)⟩, ⟨359, true, (6481/25000)⟩, ⟨45, true, (229437/1000000)⟩, ⟨145, true, (12697/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [25, 59, 22, 30, 71, 32, 38], ⟨67, true, (69867/500000)⟩⟩, ⟨.polynomial 19, [75, 4, 72, 68, 38, 8, 48], ⟨257, true, (1173/10000)⟩⟩, ⟨.polynomial 20, [74, 5, 73, 16, 3, 9, 49], ⟨357, true, (225247/1000000)⟩⟩, ⟨.polynomial 23, [67, 53, 10, 59, 17, 29, 41], ⟨479, true, (46413/250000)⟩⟩, ⟨.polynomial 24, [4, 24, 7], ⟨14, true, (91283/200000)⟩⟩, ⟨.polynomial 27, [15, 71, 68], ⟨234, true, (91961/250000)⟩⟩, ⟨.polynomial 47, [4, 23, 21], ⟨125, true, (180197/500000)⟩⟩, ⟨.polynomial 29, [5, 72, 33], ⟨259, true, (346459/1000000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (346459/1000000)⟩, ⟨125, true, (180197/500000)⟩, ⟨234, true, (91961/250000)⟩, ⟨14, true, (91283/200000)⟩, ⟨479, true, (46413/250000)⟩, ⟨357, true, (225247/1000000)⟩, ⟨257, true, (1173/10000)⟩, ⟨67, true, (69867/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 30, [67, 10, 59], ⟨136, true, (172377/500000)⟩⟩, ⟨.polynomial 31, [3], ⟨123, true, (91961/250000)⟩⟩, ⟨.polynomial 32, [23], ⟨13, true, (346109/1000000)⟩⟩, ⟨.polynomial 33, [18], ⟨134, false, (87303/100000)⟩⟩, ⟨.polynomial 33, [26], ⟨145, false, (294207/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [59, 28, 33, 84, 88, 22, 80], ⟨247, true, (118313/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 29, 34, 85, 53, 69, 22], ⟨467, true, (2649/25000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [34, 66, 14, 35, 27, 67, 36], ⟨579, true, (68657/500000)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (68657/500000)⟩, ⟨467, true, (2649/25000)⟩, ⟨247, true, (118313/500000)⟩, ⟨145, false, (294207/1000000)⟩, ⟨134, false, (87303/100000)⟩, ⟨13, true, (346109/1000000)⟩, ⟨123, true, (91961/250000)⟩, ⟨136, true, (172377/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 79, 82, 26, 90, 88, 22], ⟨56, true, (241787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [62, 80, 83, 27, 7, 5], ⟨136, false, (575157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [63, 81, 84, 28, 11, 79, 25], ⟨156, true, (54557/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [64, 82, 85, 29, 17, 16, 35], ⟨567, true, (68303/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [65, 83, 86, 30, 12, 25, 74], ⟨569, true, (7607/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 17, 86, 7, 94, 16, 91], ⟨17, true, (131559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [64, 77, 82, 85, 12, 89, 15], ⟨126, true, (15939/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [11, 31, 14, 86, 71, 70], ⟨16, false, (40879/62500)⟩⟩]
def state21 : List Endpoint := [⟨16, false, (40879/62500)⟩, ⟨126, true, (15939/40000)⟩, ⟨17, true, (131559/1000000)⟩, ⟨569, true, (7607/50000)⟩, ⟨567, true, (68303/500000)⟩, ⟨156, true, (54557/250000)⟩, ⟨136, false, (575157/1000000)⟩, ⟨56, true, (241787/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨16, false, (40879/62500)⟩, ⟨126, true, (15939/40000)⟩, ⟨17, true, (131559/1000000)⟩, ⟨569, true, (7607/50000)⟩, ⟨567, true, (68303/500000)⟩, ⟨156, true, (54557/250000)⟩, ⟨136, false, (575157/1000000)⟩, ⟨56, true, (241787/1000000)⟩, ⟨579, true, (68657/500000)⟩, ⟨467, true, (2649/25000)⟩, ⟨145, false, (294207/1000000)⟩, ⟨134, false, (87303/100000)⟩, ⟨13, true, (346109/1000000)⟩, ⟨123, true, (91961/250000)⟩, ⟨136, true, (172377/500000)⟩, ⟨234, true, (91961/250000)⟩, ⟨47, true, (18339/100000)⟩, ⟨367, true, (79377/500000)⟩, ⟨149, true, (140171/1000000)⟩, ⟨145, true, (12697/100000)⟩, ⟨146, true, (87831/500000)⟩, ⟨27, true, (103583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (12511/125000)⟩, ⟨346, false, (136413/500000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 24, 26, 28, 31, 32, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [11, 20, 14, 47, 15, 13], ⟨236, true, (46111/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 36, 18, 44, 14, 2], ⟨127, true, (123909/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [8, 37, 19, 45, 50, 21, 41], ⟨457, true, (132451/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 38, 20, 46, 48, 8], ⟨157, true, (122791/1000000)⟩⟩, ⟨.polynomial 35, [13, 39], ⟨134, true, (70581/100000)⟩⟩, ⟨.polynomial 36, [60, 7, 1], ⟨15, true, (6947/20000)⟩⟩, ⟨.polynomial 37, [61, 59, 14], ⟨59, true, (161657/500000)⟩⟩, ⟨.polynomial 38, [6, 57, 54], ⟨234, true, (92611/250000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (92611/250000)⟩, ⟨59, true, (161657/500000)⟩, ⟨15, true, (6947/20000)⟩, ⟨134, true, (70581/100000)⟩, ⟨157, true, (122791/1000000)⟩, ⟨457, true, (132451/1000000)⟩, ⟨127, true, (123909/1000000)⟩, ⟨236, true, (46111/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [0, 22, 21, 55, 19], ⟨236, true, (18547/100000)⟩⟩, ⟨.polynomial 4, [1, 28, 60, 57, 20], ⟨245, true, (22671/100000)⟩⟩, ⟨.polynomial 5, [61, 57, 60, 5, 39], ⟨146, true, (10979/62500)⟩⟩, ⟨.polynomial 45, [59, 29, 6, 49, 36], ⟨145, true, (31757/250000)⟩⟩, ⟨.polynomial 41, [68, 0, 6, 60, 34], ⟨45, true, (5749/25000)⟩⟩, ⟨.polynomial 42, [61, 49, 58, 51, 23], ⟨359, true, (12963/50000)⟩⟩, ⟨.polynomial 10, [9, 50, 56, 2, 36], ⟨149, true, (28039/200000)⟩⟩, ⟨.polynomial 11, [10, 50, 58, 4, 21], ⟨147, true, (142529/1000000)⟩⟩]
def state23 : List Endpoint := [⟨147, true, (142529/1000000)⟩, ⟨149, true, (28039/200000)⟩, ⟨359, true, (12963/50000)⟩, ⟨45, true, (5749/25000)⟩, ⟨145, true, (31757/250000)⟩, ⟨146, true, (10979/62500)⟩, ⟨245, true, (22671/100000)⟩, ⟨236, true, (18547/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [30, 71, 51, 72, 59, 23, 46], ⟨367, true, (15907/100000)⟩⟩, ⟨.polynomial 43, [9, 19, 12, 38, 30, 33, 45], ⟨37, true, (107989/500000)⟩⟩, ⟨.polynomial 44, [5, 61, 15, 30, 73, 13, 40], ⟨47, true, (46071/250000)⟩⟩, ⟨.polynomial 46, [26, 62, 23, 31, 74, 33, 41], ⟨67, true, (8827/62500)⟩⟩, ⟨.polynomial 19, [78, 4, 75, 71, 41, 8, 51], ⟨257, true, (117403/1000000)⟩⟩, ⟨.polynomial 23, [69, 55, 9, 61, 16, 29, 43], ⟨479, true, (186793/1000000)⟩⟩, ⟨.polynomial 24, [3, 24, 6], ⟨14, true, (114593/250000)⟩⟩, ⟨.polynomial 27, [14, 73, 70], ⟨234, true, (37147/100000)⟩⟩]
def state24 : List Endpoint := [⟨234, true, (37147/100000)⟩, ⟨14, true, (114593/250000)⟩, ⟨479, true, (186793/1000000)⟩, ⟨257, true, (117403/1000000)⟩, ⟨67, true, (8827/62500)⟩, ⟨47, true, (46071/250000)⟩, ⟨37, true, (107989/500000)⟩, ⟨367, true, (15907/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 47, [3, 22, 20], ⟨125, true, (364103/1000000)⟩⟩, ⟨.polynomial 29, [4, 74, 33], ⟨259, true, (347717/1000000)⟩⟩, ⟨.polynomial 30, [69, 9, 61], ⟨136, true, (34507/100000)⟩⟩, ⟨.polynomial 31, [3], ⟨123, true, (37147/100000)⟩⟩, ⟨.polynomial 32, [22], ⟨13, true, (6947/20000)⟩⟩, ⟨.polynomial 33, [17], ⟨134, false, (218243/250000)⟩⟩, ⟨.polynomial 33, [25], ⟨145, false, (29419/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 27, 33, 86, 90, 21, 82], ⟨247, true, (236887/1000000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (236887/1000000)⟩, ⟨145, false, (29419/100000)⟩, ⟨134, false, (218243/250000)⟩, ⟨13, true, (6947/20000)⟩, ⟨123, true, (37147/100000)⟩, ⟨136, true, (34507/100000)⟩, ⟨259, true, (347717/1000000)⟩, ⟨125, true, (364103/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 28, 34, 87, 55, 71, 21], ⟨467, true, (105967/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [33, 68, 13, 35, 26, 69, 36], ⟨579, true, (137643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 81, 84, 25, 92, 90, 21], ⟨56, true, (242233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 82, 85, 26, 56, 17, 16], ⟨67, true, (142099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [65, 83, 86, 27, 8, 6], ⟨136, false, (114921/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 84, 87, 28, 12, 82, 25], ⟨156, true, (27349/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [67, 85, 88, 29, 12, 24, 76], ⟨569, true, (476/3125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 17, 88, 7, 96, 16, 93], ⟨17, true, (131767/1000000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (131767/1000000)⟩, ⟨569, true, (476/3125)⟩, ⟨156, true, (27349/125000)⟩, ⟨136, false, (114921/200000)⟩, ⟨67, true, (142099/1000000)⟩, ⟨56, true, (242233/1000000)⟩, ⟨579, true, (137643/1000000)⟩, ⟨467, true, (105967/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨17, true, (131767/1000000)⟩, ⟨569, true, (476/3125)⟩, ⟨156, true, (27349/125000)⟩, ⟨136, false, (114921/200000)⟩, ⟨67, true, (142099/1000000)⟩, ⟨56, true, (242233/1000000)⟩, ⟨579, true, (137643/1000000)⟩, ⟨467, true, (105967/1000000)⟩, ⟨145, false, (29419/100000)⟩, ⟨134, false, (218243/250000)⟩, ⟨13, true, (6947/20000)⟩, ⟨123, true, (37147/100000)⟩, ⟨136, true, (34507/100000)⟩, ⟨125, true, (364103/1000000)⟩, ⟨234, true, (37147/100000)⟩, ⟨47, true, (46071/250000)⟩, ⟨367, true, (15907/100000)⟩, ⟨149, true, (28039/200000)⟩, ⟨145, true, (31757/250000)⟩, ⟨146, true, (10979/62500)⟩, ⟨27, true, (103583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (12511/125000)⟩, ⟨346, false, (136413/500000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 21, 23, 25, 28, 29, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [25, 38, 43, 46, 11, 50, 13], ⟨126, true, (80283/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [10, 20, 13, 47, 32, 31], ⟨16, false, (654057/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [11, 21, 14, 48, 16, 13], ⟨236, true, (186409/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 37, 19, 45, 14, 2], ⟨127, true, (125091/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [7, 38, 20, 46, 51, 22, 42], ⟨457, true, (33131/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 39, 21, 47, 49, 7], ⟨157, true, (123/1000)⟩⟩, ⟨.polynomial 35, [13, 40], ⟨134, true, (705817/1000000)⟩⟩, ⟨.polynomial 36, [61, 7, 1], ⟨15, true, (347767/1000000)⟩⟩]
def state27 : List Endpoint := [⟨15, true, (347767/1000000)⟩, ⟨134, true, (705817/1000000)⟩, ⟨157, true, (123/1000)⟩, ⟨457, true, (33131/250000)⟩, ⟨127, true, (125091/1000000)⟩, ⟨236, true, (186409/1000000)⟩, ⟨16, false, (654057/1000000)⟩, ⟨126, true, (80283/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [62, 60, 14], ⟨59, true, (323643/1000000)⟩⟩, ⟨.polynomial 38, [6, 58, 55], ⟨234, true, (372409/1000000)⟩⟩, ⟨.polynomial 40, [0, 22, 21, 56, 19], ⟨236, true, (9339/50000)⟩⟩, ⟨.polynomial 4, [1, 29, 61, 58, 20], ⟨245, true, (45407/200000)⟩⟩, ⟨.polynomial 5, [62, 58, 61, 5, 40], ⟨146, true, (35133/200000)⟩⟩, ⟨.polynomial 45, [60, 30, 6, 50, 37], ⟨145, true, (127037/1000000)⟩⟩, ⟨.polynomial 41, [69, 0, 6, 61, 35], ⟨45, true, (230129/1000000)⟩⟩, ⟨.polynomial 42, [62, 50, 59, 52, 23], ⟨359, true, (10371/40000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (10371/40000)⟩, ⟨45, true, (230129/1000000)⟩, ⟨145, true, (127037/1000000)⟩, ⟨146, true, (35133/200000)⟩, ⟨245, true, (45407/200000)⟩, ⟨236, true, (9339/50000)⟩, ⟨234, true, (372409/1000000)⟩, ⟨59, true, (323643/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 10, [9, 51, 57, 2, 37], ⟨149, true, (701/5000)⟩⟩, ⟨.polynomial 11, [10, 51, 59, 4, 20], ⟨147, true, (35667/250000)⟩⟩, ⟨.polynomial 15, [30, 72, 52, 73, 60, 23, 47], ⟨367, true, (79589/500000)⟩⟩, ⟨.polynomial 43, [9, 19, 12, 39, 30, 34, 46], ⟨37, true, (87/400)⟩⟩, ⟨.polynomial 44, [5, 62, 15, 30, 74, 13, 41], ⟨47, true, (18457/100000)⟩⟩, ⟨.polynomial 19, [78, 3, 75, 71, 41, 7, 51], ⟨257, true, (117437/1000000)⟩⟩, ⟨.polynomial 23, [69, 55, 8, 61, 15, 28, 43], ⟨479, true, (93559/500000)⟩⟩, ⟨.polynomial 24, [2, 23, 5], ⟨14, true, (91801/200000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (91801/200000)⟩, ⟨479, true, (93559/500000)⟩, ⟨257, true, (117437/1000000)⟩, ⟨47, true, (18457/100000)⟩, ⟨37, true, (87/400)⟩, ⟨367, true, (79589/500000)⟩, ⟨147, true, (35667/250000)⟩, ⟨149, true, (701/5000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 27, [13, 73, 70], ⟨234, true, (18639/50000)⟩⟩, ⟨.polynomial 47, [3, 21, 19], ⟨125, true, (45691/125000)⟩⟩, ⟨.polynomial 29, [4, 74, 32], ⟨259, true, (4351/12500)⟩⟩, ⟨.polynomial 30, [69, 8, 61], ⟨136, true, (172589/500000)⟩⟩, ⟨.polynomial 31, [3], ⟨123, true, (18639/50000)⟩⟩, ⟨.polynomial 32, [21], ⟨13, true, (347767/1000000)⟩⟩, ⟨.polynomial 33, [16], ⟨134, false, (872963/1000000)⟩⟩, ⟨.polynomial 33, [24], ⟨145, false, (294183/1000000)⟩⟩]
def state30 : List Endpoint := [⟨145, false, (294183/1000000)⟩, ⟨134, false, (872963/1000000)⟩, ⟨13, true, (347767/1000000)⟩, ⟨123, true, (18639/50000)⟩, ⟨136, true, (172589/500000)⟩, ⟨259, true, (4351/12500)⟩, ⟨125, true, (45691/125000)⟩, ⟨234, true, (18639/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 26, 32, 86, 90, 20, 82], ⟨247, true, (29621/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 27, 33, 87, 55, 71, 20], ⟨467, true, (105969/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [32, 68, 38, 34, 25, 69, 35], ⟨579, true, (27549/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 81, 84, 24, 92, 90, 20], ⟨56, true, (242389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 82, 85, 25, 56, 16, 15], ⟨67, true, (71277/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [65, 83, 86, 26, 8, 6], ⟨136, false, (287207/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 84, 87, 27, 12, 82, 24], ⟨156, true, (218999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [67, 85, 88, 28, 12, 23, 76], ⟨569, true, (152373/1000000)⟩⟩]
def state31 : List Endpoint := [⟨569, true, (152373/1000000)⟩, ⟨156, true, (218999/1000000)⟩, ⟨136, false, (287207/500000)⟩, ⟨67, true, (71277/500000)⟩, ⟨56, true, (242389/1000000)⟩, ⟨579, true, (27549/200000)⟩, ⟨467, true, (105969/1000000)⟩, ⟨247, true, (29621/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨569, true, (152373/1000000)⟩, ⟨156, true, (218999/1000000)⟩, ⟨136, false, (287207/500000)⟩, ⟨67, true, (71277/500000)⟩, ⟨56, true, (242389/1000000)⟩, ⟨579, true, (27549/200000)⟩, ⟨467, true, (105969/1000000)⟩, ⟨247, true, (29621/125000)⟩, ⟨145, false, (294183/1000000)⟩, ⟨134, false, (872963/1000000)⟩, ⟨13, true, (347767/1000000)⟩, ⟨123, true, (18639/50000)⟩, ⟨136, true, (172589/500000)⟩, ⟨125, true, (45691/125000)⟩, ⟨234, true, (18639/50000)⟩, ⟨14, true, (91801/200000)⟩, ⟨479, true, (93559/500000)⟩, ⟨47, true, (18457/100000)⟩, ⟨367, true, (79589/500000)⟩, ⟨149, true, (701/5000)⟩, ⟨145, true, (127037/1000000)⟩, ⟨146, true, (35133/200000)⟩, ⟨134, true, (705817/1000000)⟩, ⟨27, true, (103583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (12511/125000)⟩, ⟨346, false, (136413/500000)⟩, ⟨349, false, (5195070373/6300100000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 23, 26, 27, 33, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [29, 16, 51, 7, 59, 15, 56], ⟨17, true, (65917/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [29, 42, 47, 50, 12, 54, 14], ⟨126, true, (12579/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [11, 23, 14, 51, 36, 35], ⟨16, false, (81757/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [12, 24, 15, 52, 17, 14], ⟨236, true, (93557/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [6, 41, 22, 49, 15, 2], ⟨127, true, (5021/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [7, 42, 23, 50, 55, 25, 46], ⟨457, true, (66273/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 43, 24, 51, 28, 27], ⟨147, true, (28543/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 44, 25, 52, 54, 8], ⟨157, true, (4923/40000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (4923/40000)⟩, ⟨147, true, (28543/200000)⟩, ⟨457, true, (66273/500000)⟩, ⟨127, true, (5021/40000)⟩, ⟨236, true, (93557/500000)⟩, ⟨16, false, (81757/125000)⟩, ⟨126, true, (12579/31250)⟩, ⟨17, true, (65917/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 35, [14, 45], ⟨134, true, (705819/1000000)⟩⟩, ⟨.polynomial 36, [66, 8, 1], ⟨15, true, (347909/1000000)⟩⟩, ⟨.polynomial 37, [67, 65, 15], ⟨59, true, (64749/200000)⟩⟩, ⟨.polynomial 38, [7, 63, 60], ⟨234, true, (186557/500000)⟩⟩, ⟨.polynomial 40, [0, 24, 23, 61, 21], ⟨236, true, (93623/500000)⟩⟩, ⟨.polynomial 4, [1, 33, 66, 63, 22], ⟨245, true, (28393/125000)⟩⟩, ⟨.polynomial 45, [64, 33, 5, 54, 41], ⟨145, true, (127039/1000000)⟩⟩, ⟨.polynomial 41, [73, 0, 5, 65, 39], ⟨45, true, (46037/200000)⟩⟩]
def state33 : List Endpoint := [⟨45, true, (46037/200000)⟩, ⟨145, true, (127039/1000000)⟩, ⟨245, true, (28393/125000)⟩, ⟨236, true, (93623/500000)⟩, ⟨234, true, (186557/500000)⟩, ⟨59, true, (64749/200000)⟩, ⟨15, true, (347909/1000000)⟩, ⟨134, true, (705819/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 42, [66, 54, 63, 56, 24], ⟨359, true, (259281/1000000)⟩⟩, ⟨.polynomial 10, [8, 55, 61, 2, 41], ⟨149, true, (140201/1000000)⟩⟩, ⟨.polynomial 15, [30, 75, 55, 76, 63, 22, 50], ⟨367, true, (31843/200000)⟩⟩, ⟨.polynomial 43, [7, 18, 10, 42, 30, 36, 49], ⟨37, true, (13627/62500)⟩⟩, ⟨.polynomial 44, [4, 65, 14, 30, 77, 11, 44], ⟨47, true, (36933/200000)⟩⟩, ⟨.polynomial 19, [81, 14, 78, 74, 44, 6, 54], ⟨257, true, (14681/125000)⟩⟩, ⟨.polynomial 23, [72, 58, 7, 64, 13, 27, 46], ⟨479, true, (93609/500000)⟩⟩, ⟨.polynomial 24, [2, 22, 16], ⟨14, true, (229607/500000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (229607/500000)⟩, ⟨479, true, (93609/500000)⟩, ⟨257, true, (14681/125000)⟩, ⟨47, true, (36933/200000)⟩, ⟨37, true, (13627/62500)⟩, ⟨367, true, (31843/200000)⟩, ⟨149, true, (140201/1000000)⟩, ⟨359, true, (259281/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 27, [11, 76, 73], ⟨234, true, (186623/500000)⟩⟩, ⟨.polynomial 47, [3, 20, 17], ⟨125, true, (11439/31250)⟩⟩, ⟨.polynomial 29, [4, 77, 31], ⟨259, true, (348193/1000000)⟩⟩, ⟨.polynomial 30, [72, 8, 64], ⟨136, true, (69043/200000)⟩⟩, ⟨.polynomial 31, [3], ⟨123, true, (186623/500000)⟩⟩, ⟨.polynomial 32, [19], ⟨13, true, (347909/1000000)⟩⟩, ⟨.polynomial 33, [15], ⟨134, false, (872961/1000000)⟩⟩, ⟨.polynomial 33, [22], ⟨145, false, (294181/1000000)⟩⟩]
def state35 : List Endpoint := [⟨145, false, (294181/1000000)⟩, ⟨134, false, (872961/1000000)⟩, ⟨13, true, (347909/1000000)⟩, ⟨123, true, (186623/500000)⟩, ⟨136, true, (69043/200000)⟩, ⟨259, true, (348193/1000000)⟩, ⟨125, true, (11439/31250)⟩, ⟨234, true, (186623/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 24, 31, 89, 93, 18, 85], ⟨247, true, (47399/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 25, 32, 90, 58, 74, 54], ⟨467, true, (10597/100000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [31, 71, 37, 33, 23, 72, 34], ⟨579, true, (8611/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [66, 84, 87, 22, 95, 93, 19], ⟨56, true, (60611/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 85, 88, 23, 59, 16, 15], ⟨67, true, (142713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [68, 86, 89, 24, 8, 6], ⟨136, false, (574347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [69, 87, 90, 25, 12, 85, 23], ⟨156, true, (109537/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [70, 88, 91, 26, 12, 22, 79], ⟨569, true, (15239/100000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (15239/100000)⟩, ⟨156, true, (109537/500000)⟩, ⟨136, false, (574347/1000000)⟩, ⟨67, true, (142713/1000000)⟩, ⟨56, true, (60611/250000)⟩, ⟨579, true, (8611/62500)⟩, ⟨467, true, (10597/100000)⟩, ⟨247, true, (47399/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨569, true, (15239/100000)⟩, ⟨156, true, (109537/500000)⟩, ⟨136, false, (574347/1000000)⟩, ⟨67, true, (142713/1000000)⟩, ⟨56, true, (60611/250000)⟩, ⟨579, true, (8611/62500)⟩, ⟨467, true, (10597/100000)⟩, ⟨247, true, (47399/200000)⟩, ⟨145, false, (294181/1000000)⟩, ⟨134, false, (872961/1000000)⟩, ⟨13, true, (347909/1000000)⟩, ⟨123, true, (186623/500000)⟩, ⟨136, true, (69043/200000)⟩, ⟨125, true, (11439/31250)⟩, ⟨234, true, (186623/500000)⟩, ⟨14, true, (229607/500000)⟩, ⟨479, true, (93609/500000)⟩, ⟨47, true, (36933/200000)⟩, ⟨367, true, (31843/200000)⟩, ⟨149, true, (140201/1000000)⟩, ⟨145, true, (127039/1000000)⟩, ⟨134, true, (705819/1000000)⟩, ⟨16, false, (81757/125000)⟩, ⟨146, true, (35133/200000)⟩, ⟨27, true, (103583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨346, false, (136413/500000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 22, 25, 31, 37, 61, 63, 64, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [28, 16, 48, 7, 56, 15, 53], ⟨17, true, (8241/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [28, 40, 44, 47, 12, 51, 14], ⟨126, true, (100733/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [11, 25, 14, 48, 16, 13], ⟨236, true, (46841/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [5, 38, 21, 45, 14, 1], ⟨127, true, (125681/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [6, 39, 22, 46, 51, 24, 43], ⟨457, true, (132553/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 40, 23, 47, 26, 28], ⟨147, true, (35683/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 41, 24, 48, 50, 7], ⟨157, true, (123101/1000000)⟩⟩, ⟨.polynomial 35, [13, 42], ⟨134, true, (35291/50000)⟩⟩]
def state37 : List Endpoint := [⟨134, true, (35291/50000)⟩, ⟨157, true, (123101/1000000)⟩, ⟨147, true, (35683/250000)⟩, ⟨457, true, (132553/1000000)⟩, ⟨127, true, (125681/1000000)⟩, ⟨236, true, (46841/250000)⟩, ⟨126, true, (100733/250000)⟩, ⟨17, true, (8241/62500)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 36, [62, 7, 1], ⟨15, true, (347957/1000000)⟩⟩, ⟨.polynomial 37, [63, 61, 14], ⟨59, true, (5059/15625)⟩⟩, ⟨.polynomial 38, [7, 59, 56], ⟨234, true, (93341/250000)⟩⟩, ⟨.polynomial 48, [17, 48, 44], ⟨478, true, (29197/100000)⟩⟩, ⟨.polynomial 40, [1, 24, 23, 58, 21], ⟨236, true, (187411/1000000)⟩⟩, ⟨.polynomial 4, [2, 33, 63, 60, 22], ⟨245, true, (113591/500000)⟩⟩, ⟨.polynomial 5, [64, 60, 63, 6, 44], ⟨146, true, (87833/500000)⟩⟩, ⟨.polynomial 41, [70, 35, 6, 62, 40], ⟨45, true, (57551/250000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (57551/250000)⟩, ⟨146, true, (87833/500000)⟩, ⟨245, true, (113591/500000)⟩, ⟨236, true, (187411/1000000)⟩, ⟨478, true, (29197/100000)⟩, ⟨234, true, (93341/250000)⟩, ⟨59, true, (5059/15625)⟩, ⟨15, true, (347957/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [63, 52, 60, 54, 24], ⟨359, true, (259283/1000000)⟩⟩, ⟨.polynomial 15, [29, 71, 52, 72, 59, 21, 48], ⟨367, true, (39807/250000)⟩⟩, ⟨.polynomial 43, [7, 17, 10, 42, 29, 35, 47], ⟨37, true, (218217/1000000)⟩⟩, ⟨.polynomial 44, [3, 61, 14, 29, 73, 11, 44], ⟨47, true, (184697/1000000)⟩⟩, ⟨.polynomial 19, [77, 14, 74, 70, 44, 40, 52], ⟨257, true, (29363/250000)⟩⟩, ⟨.polynomial 23, [68, 55, 41, 61, 13, 26, 46], ⟨479, true, (187249/1000000)⟩⟩, ⟨.polynomial 24, [2, 21, 16], ⟨14, true, (91857/200000)⟩⟩, ⟨.polynomial 27, [10, 72, 69], ⟨234, true, (373411/1000000)⟩⟩]
def state39 : List Endpoint := [⟨234, true, (373411/1000000)⟩, ⟨14, true, (91857/200000)⟩, ⟨479, true, (187249/1000000)⟩, ⟨257, true, (29363/250000)⟩, ⟨47, true, (184697/1000000)⟩, ⟨37, true, (218217/1000000)⟩, ⟨367, true, (39807/250000)⟩, ⟨359, true, (259283/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 47, [3, 20, 17], ⟨125, true, (183117/500000)⟩⟩, ⟨.polynomial 29, [4, 73, 30], ⟨259, true, (87057/250000)⟩⟩, ⟨.polynomial 30, [68, 8, 61], ⟨136, true, (86307/250000)⟩⟩, ⟨.polynomial 31, [3], ⟨123, true, (373411/1000000)⟩⟩, ⟨.polynomial 32, [19], ⟨13, true, (347957/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 22, 28, 83, 87, 15, 79], ⟨247, true, (59251/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [52, 65, 33, 29, 20, 66, 30], ⟨579, true, (68893/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 77, 80, 18, 88, 86, 15], ⟨56, true, (242463/1000000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (242463/1000000)⟩, ⟨579, true, (68893/500000)⟩, ⟨247, true, (59251/250000)⟩, ⟨13, true, (347957/1000000)⟩, ⟨123, true, (373411/1000000)⟩, ⟨136, true, (86307/250000)⟩, ⟨259, true, (87057/250000)⟩, ⟨125, true, (183117/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨56, true, (242463/1000000)⟩, ⟨579, true, (68893/500000)⟩, ⟨247, true, (59251/250000)⟩, ⟨13, true, (347957/1000000)⟩, ⟨123, true, (373411/1000000)⟩, ⟨136, true, (86307/250000)⟩, ⟨259, true, (87057/250000)⟩, ⟨125, true, (183117/500000)⟩, ⟨234, true, (373411/1000000)⟩, ⟨14, true, (91857/200000)⟩, ⟨479, true, (187249/1000000)⟩, ⟨47, true, (184697/1000000)⟩, ⟨37, true, (218217/1000000)⟩, ⟨367, true, (39807/250000)⟩, ⟨359, true, (259283/1000000)⟩, ⟨146, true, (87833/500000)⟩, ⟨236, true, (187411/1000000)⟩, ⟨478, true, (29197/100000)⟩, ⟨134, true, (35291/50000)⟩, ⟨134, false, (872961/1000000)⟩, ⟨149, true, (140201/1000000)⟩, ⟨145, true, (127039/1000000)⟩, ⟨16, false, (81757/125000)⟩, ⟨27, true, (103583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨346, false, (136413/500000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11028143763/63001000000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 24, 41, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [28, 44, 47, 16, 23, 12, 11], ⟨67, true, (142769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [29, 45, 48, 17, 5, 20], ⟨136, false, (574323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [30, 46, 49, 18, 9, 44, 23], ⟨156, true, (2191/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [31, 47, 50, 19, 9, 17, 39], ⟨569, true, (30479/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [31, 14, 50, 6, 58, 13, 55], ⟨17, true, (16483/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [31, 42, 46, 49, 9, 53, 12], ⟨126, true, (100769/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [25, 21, 11, 50, 14, 10], ⟨236, true, (46863/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [5, 40, 20, 47, 11, 1], ⟨127, true, (15717/125000)⟩⟩]
def state41 : List Endpoint := [⟨127, true, (15717/125000)⟩, ⟨236, true, (46863/250000)⟩, ⟨126, true, (100769/250000)⟩, ⟨17, true, (16483/125000)⟩, ⟨569, true, (30479/200000)⟩, ⟨156, true, (2191/10000)⟩, ⟨136, false, (574323/1000000)⟩, ⟨67, true, (142769/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [6, 41, 21, 48, 53, 29, 45], ⟨457, true, (33139/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 42, 22, 49, 27, 24], ⟨147, true, (71369/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 43, 23, 50, 52, 7], ⟨157, true, (123111/1000000)⟩⟩, ⟨.polynomial 36, [63, 6, 0], ⟨15, true, (13919/40000)⟩⟩, ⟨.polynomial 37, [64, 62, 13], ⟨59, true, (161893/500000)⟩⟩, ⟨.polynomial 38, [6, 60, 57], ⟨234, true, (93363/250000)⟩⟩, ⟨.polynomial 40, [0, 19, 18, 58, 33], ⟨236, true, (187469/1000000)⟩⟩, ⟨.polynomial 4, [1, 36, 63, 60, 34], ⟨245, true, (45439/200000)⟩⟩]
def state42 : List Endpoint := [⟨245, true, (45439/200000)⟩, ⟨236, true, (187469/1000000)⟩, ⟨234, true, (93363/250000)⟩, ⟨59, true, (161893/500000)⟩, ⟨15, true, (13919/40000)⟩, ⟨157, true, (123111/1000000)⟩, ⟨147, true, (71369/500000)⟩, ⟨457, true, (33139/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 41, [69, 37, 4, 61, 40], ⟨45, true, (230211/1000000)⟩⟩, ⟨.polynomial 15, [22, 69, 50, 70, 57, 17, 46], ⟨367, true, (2488/15625)⟩⟩, ⟨.polynomial 44, [1, 58, 9, 21, 70, 36, 42], ⟨47, true, (46177/250000)⟩⟩, ⟨.polynomial 19, [74, 9, 71, 67, 42, 40, 49], ⟨257, true, (58727/500000)⟩⟩, ⟨.polynomial 23, [65, 52, 41, 58, 38, 21, 44], ⟨479, true, (187259/1000000)⟩⟩, ⟨.polynomial 24, [2, 16, 11], ⟨14, true, (45931/100000)⟩⟩, ⟨.polynomial 27, [7, 69, 66], ⟨234, true, (373469/1000000)⟩⟩, ⟨.polynomial 47, [3, 15, 12], ⟨125, true, (366301/1000000)⟩⟩]
def state43 : List Endpoint := [⟨125, true, (366301/1000000)⟩, ⟨234, true, (373469/1000000)⟩, ⟨14, true, (45931/100000)⟩, ⟨479, true, (187259/1000000)⟩, ⟨257, true, (58727/500000)⟩, ⟨47, true, (46177/250000)⟩, ⟨367, true, (2488/15625)⟩, ⟨45, true, (230211/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 30, [64, 6, 57], ⟨136, true, (21577/62500)⟩⟩, ⟨.polynomial 31, [2], ⟨123, true, (373469/1000000)⟩⟩, ⟨.polynomial 32, [14], ⟨13, true, (13919/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [57, 17, 22, 8, 84, 4, 1], ⟨237, true, (42183/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [57, 17, 23, 80, 84, 12, 76], ⟨247, true, (14813/62500)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [51, 62, 28, 24, 16, 63, 25], ⟨579, true, (137789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 74, 77, 15, 85, 83, 13], ⟨56, true, (24247/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [59, 75, 78, 16, 5, 50], ⟨136, false, (114863/200000)⟩⟩]
def state44 : List Endpoint := [⟨136, false, (114863/200000)⟩, ⟨56, true, (24247/100000)⟩, ⟨579, true, (137789/1000000)⟩, ⟨247, true, (14813/62500)⟩, ⟨237, true, (42183/200000)⟩, ⟨13, true, (13919/40000)⟩, ⟨123, true, (373469/1000000)⟩, ⟨136, true, (21577/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨136, false, (114863/200000)⟩, ⟨56, true, (24247/100000)⟩, ⟨579, true, (137789/1000000)⟩, ⟨247, true, (14813/62500)⟩, ⟨237, true, (42183/200000)⟩, ⟨13, true, (13919/40000)⟩, ⟨123, true, (373469/1000000)⟩, ⟨136, true, (21577/62500)⟩, ⟨125, true, (366301/1000000)⟩, ⟨234, true, (373469/1000000)⟩, ⟨14, true, (45931/100000)⟩, ⟨479, true, (187259/1000000)⟩, ⟨367, true, (2488/15625)⟩, ⟨236, true, (187469/1000000)⟩, ⟨457, true, (33139/250000)⟩, ⟨146, true, (87833/500000)⟩, ⟨478, true, (29197/100000)⟩, ⟨134, true, (35291/50000)⟩, ⟨134, false, (872961/1000000)⟩, ⟨149, true, (140201/1000000)⟩, ⟨145, true, (127039/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨346, false, (136413/500000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨249, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (13583483/25100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (540823/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542330973337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11028143763/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 23, 47, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [25, 39, 42, 13, 8, 37, 20], ⟨156, true, (21911/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [25, 12, 42, 4, 50, 11, 47], ⟨17, true, (131867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [20, 17, 9, 41, 11, 8], ⟨236, true, (187483/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [3, 32, 15, 38, 21, 25], ⟨347, false, (31721/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [4, 33, 16, 39, 21, 19], ⟨147, true, (7137/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [5, 34, 17, 40, 42, 4], ⟨157, true, (61557/500000)⟩⟩, ⟨.polynomial 36, [53, 4, 0], ⟨15, true, (347981/1000000)⟩⟩, ⟨.polynomial 37, [54, 52, 9], ⟨59, true, (323789/1000000)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (323789/1000000)⟩, ⟨15, true, (347981/1000000)⟩, ⟨157, true, (61557/500000)⟩, ⟨147, true, (7137/50000)⟩, ⟨347, false, (31721/50000)⟩, ⟨236, true, (187483/1000000)⟩, ⟨17, true, (131867/1000000)⟩, ⟨156, true, (21911/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 38, [5, 50, 47], ⟨234, true, (373483/1000000)⟩⟩, ⟨.polynomial 40, [0, 16, 15, 48, 27], ⟨236, true, (187489/1000000)⟩⟩, ⟨.polynomial 4, [1, 30, 53, 50, 28], ⟨245, true, (227199/1000000)⟩⟩, ⟨.polynomial 41, [59, 31, 4, 51, 32], ⟨45, true, (230213/1000000)⟩⟩, ⟨.polynomial 15, [19, 59, 41, 60, 47, 13, 38], ⟨367, true, (79617/500000)⟩⟩, ⟨.polynomial 44, [1, 48, 27, 18, 60, 30, 34], ⟨47, true, (184711/1000000)⟩⟩, ⟨.polynomial 49, [5, 41, 17, 48, 18, 45, 10], ⟨268, true, (12041/100000)⟩⟩, ⟨.polynomial 23, [55, 43, 35, 48, 32, 17, 36], ⟨479, true, (187261/1000000)⟩⟩]
def state46 : List Endpoint := [⟨479, true, (187261/1000000)⟩, ⟨268, true, (12041/100000)⟩, ⟨47, true, (184711/1000000)⟩, ⟨367, true, (79617/500000)⟩, ⟨45, true, (230213/1000000)⟩, ⟨245, true, (227199/1000000)⟩, ⟨236, true, (187489/1000000)⟩, ⟨234, true, (373483/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 24, [2, 14, 11], ⟨14, true, (229659/500000)⟩⟩, ⟨.polynomial 27, [7, 59, 56], ⟨234, true, (373489/1000000)⟩⟩, ⟨.polynomial 50, [60, 3, 49], ⟨248, true, (30641/100000)⟩⟩, ⟨.polynomial 30, [54, 6, 48], ⟨136, true, (172617/500000)⟩⟩, ⟨.polynomial 31, [2], ⟨123, true, (373489/1000000)⟩⟩, ⟨.polynomial 32, [14], ⟨13, true, (347981/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [48, 16, 20, 69, 72, 11, 65], ⟨247, true, (237009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 7, 64, 0, 72, 6, 69], ⟨17, true, (32967/250000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (32967/250000)⟩, ⟨247, true, (237009/1000000)⟩, ⟨13, true, (347981/1000000)⟩, ⟨123, true, (373489/1000000)⟩, ⟨136, true, (172617/500000)⟩, ⟨248, true, (30641/100000)⟩, ⟨234, true, (373489/1000000)⟩, ⟨14, true, (229659/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨17, true, (32967/250000)⟩, ⟨13, true, (347981/1000000)⟩, ⟨123, true, (373489/1000000)⟩, ⟨136, true, (172617/500000)⟩, ⟨248, true, (30641/100000)⟩, ⟨234, true, (373489/1000000)⟩, ⟨14, true, (229659/500000)⟩, ⟨59, true, (323789/1000000)⟩, ⟨15, true, (347981/1000000)⟩, ⟨146, true, (87833/500000)⟩, ⟨478, true, (29197/100000)⟩, ⟨134, true, (35291/50000)⟩, ⟨134, false, (872961/1000000)⟩, ⟨149, true, (140201/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨345, false, (11516517/25100000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 2, 3, 4, 5, 6, 7, 16, 17, 39, 40, 41, 42, 43, 45, 47, 53, 54, 55, 56, 60, 62, 63, 64, 65, 66, 68, 70, 71, 73, 75] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [15, 19, 20, 22, 1, 6, 8], ⟨16, true, (92637/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [13, 10, 4, 23, 6, 3], ⟨236, true, (93747/500000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (93747/500000)⟩, ⟨16, true, (92637/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-229659/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-323789/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-373489/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-30641/100000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-35291/50000),[])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-140201/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93747/500000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-92637/250000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-172617/500000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-32967/250000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-29197/100000),[])]
def factor31 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (229659/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((229659/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (323789/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((323789/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (373489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((373489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (30641/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((30641/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (35291/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((35291/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (140201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((140201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93747/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93747/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (92637/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((92637/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (172617/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((172617/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (32967/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((32967/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation24.terms (by simpa [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (29197/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((29197/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((1001/8000),(204521/500000)), ((15681/125000),(421199/1000000)), ((294029/500000),(434121/500000)), ((294029/500000),(821509/1000000)), ((294029/500000),(821509/1000000)), ((294029/500000),(433233/500000)), ((168219/250000),(429819/500000)), ((252261/1000000),(591361/1000000)), ((218061/1000000),(214093/500000)), ((93931/200000),(347071/500000)), ((754857/1000000),1), ((1001/8000),(457841/1000000)), ((15681/125000),(461031/1000000)), ((760573/1000000),1)]

def box0 : Box := [((31/251),(417177/1000000)), ((31/251),(225189/500000)), ((274811/500000),(220/251)), ((540823/1000000),(220/251)), ((540823/1000000),(433253/500000)), ((582823/1000000),(220/251)), ((117919/250000),(220/251)), ((121033/500000),(161721/250000)), ((67351/500000),(505493/1000000)), ((45539/125000),(735103/1000000)), ((179797/250000),1), ((31/251),(526909/1000000)), ((31/251),(507081/1000000)), ((711629/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(417177/1000000)⟩, ⟨0,5,true,(582823/1000000)⟩, ⟨1,12,false,(507081/1000000)⟩, ⟨2,1,false,(225189/500000)⟩, ⟨2,2,true,(274811/500000)⟩, ⟨3,11,false,(526909/1000000)⟩, ⟨4,10,true,(179797/250000)⟩, ⟨5,4,false,(433253/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(417177/1000000)), ((31/251),(225189/500000)), ((274811/500000),(220/251)), ((141491/250000),(220/251)), ((540823/1000000),(843671/1000000)), ((582823/1000000),(870863/1000000)), ((62001/125000),(220/251)), ((248999/1000000),(161721/250000)), ((67351/500000),(505493/1000000)), ((45539/125000),(735103/1000000)), ((179797/250000),1), ((31/251),(526909/1000000)), ((31/251),(507081/1000000)), ((377063/500000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(141491/250000)⟩, ⟨7,4,false,(843671/1000000)⟩, ⟨8,13,true,(28579/40000)⟩, ⟨9,5,false,(870863/1000000)⟩, ⟨9,13,true,(377063/500000)⟩, ⟨10,7,true,(248999/1000000)⟩, ⟨11,6,true,(495811/1000000)⟩, ⟨12,6,true,(62001/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(417177/1000000)), ((31/251),(225189/500000)), ((274811/500000),(437781/500000)), ((141491/250000),(870863/1000000)), ((540823/1000000),(843671/1000000)), ((582823/1000000),(870863/1000000)), ((63693/100000),(220/251)), ((248999/1000000),(161721/250000)), ((43301/200000),(93547/200000)), ((52131/125000),(71967/100000)), ((179797/250000),1), ((31/251),(526909/1000000)), ((31/251),(507081/1000000)), ((377063/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(35289/200000)⟩, ⟨14,9,false,(71967/100000)⟩, ⟨15,8,false,(93547/200000)⟩, ⟨15,9,true,(52131/125000)⟩, ⟨16,8,true,(43301/200000)⟩, ⟨17,6,true,(63693/100000)⟩, ⟨18,3,false,(870863/1000000)⟩, ⟨19,2,false,(437781/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61907/500000),(417177/1000000)), ((124489/1000000),(224793/500000)), ((141491/250000),(437781/500000)), ((141491/250000),(843671/1000000)), ((141491/250000),(843671/1000000)), ((582823/1000000),(870863/1000000)), ((63693/100000),(220/251)), ((248999/1000000),(161721/250000)), ((43301/200000),(93547/200000)), ((52131/125000),(71967/100000)), ((179797/250000),1), ((31/251),(526909/1000000)), ((62219/500000),(507081/1000000)), ((377063/500000),1)]
def cutGroup3 : List Cut := [⟨20,12,true,(62219/500000)⟩, ⟨21,1,true,(62219/500000)⟩, ⟨22,3,false,(843671/1000000)⟩, ⟨22,4,true,(141491/250000)⟩, ⟨23,1,false,(224793/500000)⟩, ⟨24,2,true,(141491/250000)⟩, ⟨25,0,true,(61907/500000)⟩, ⟨26,1,true,(124489/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61907/500000),(82309/200000)), ((124489/1000000),(432867/1000000)), ((35449/62500),(437781/500000)), ((141491/250000),(843671/1000000)), ((141491/250000),(843671/1000000)), ((145783/250000),(870863/1000000)), ((63693/100000),(220/251)), ((248999/1000000),(161721/250000)), ((43301/200000),(93547/200000)), ((52131/125000),(71967/100000)), ((179797/250000),1), ((61911/500000),(493693/1000000)), ((124489/1000000),(29633/62500)), ((377063/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,false,(82309/200000)⟩, ⟨0,5,true,(145783/250000)⟩, ⟨1,12,false,(29633/62500)⟩, ⟨27,12,true,(124489/1000000)⟩, ⟨28,11,true,(61911/500000)⟩, ⟨2,1,false,(432867/1000000)⟩, ⟨2,2,true,(35449/62500)⟩, ⟨3,11,false,(493693/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61907/500000),(82309/200000)), ((124489/1000000),(432867/1000000)), ((35449/62500),(870807/1000000)), ((144969/250000),(843671/1000000)), ((141491/250000),(10387/12500)), ((145783/250000),(21709/25000)), ((63693/100000),(220/251)), ((10049/40000),(161721/250000)), ((43301/200000),(93547/200000)), ((52131/125000),(71967/100000)), ((740939/1000000),1), ((61911/500000),(493693/1000000)), ((124489/1000000),(29633/62500)), ((757503/1000000),1)]
def cutGroup5 : List Cut := [⟨4,2,false,(870807/1000000)⟩, ⟨4,10,true,(740939/1000000)⟩, ⟨5,4,false,(419481/500000)⟩, ⟨6,3,true,(144969/250000)⟩, ⟨7,4,false,(10387/12500)⟩, ⟨9,5,false,(21709/25000)⟩, ⟨9,13,true,(757503/1000000)⟩, ⟨10,7,true,(10049/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((61907/500000),(82309/200000)), ((124489/1000000),(432867/1000000)), ((35449/62500),(870807/1000000)), ((144969/250000),(843671/1000000)), ((141491/250000),(10387/12500)), ((145783/250000),(21709/25000)), ((164859/250000),(870807/1000000)), ((10049/40000),(612953/1000000)), ((217489/1000000),(223233/500000)), ((464021/1000000),(353249/500000)), ((740939/1000000),1), ((61911/500000),(471021/1000000)), ((124489/1000000),(29633/62500)), ((757503/1000000),1)]
def cutGroup6 : List Cut := [⟨29,6,false,(870807/1000000)⟩, ⟨30,11,false,(471021/1000000)⟩, ⟨14,9,false,(353249/500000)⟩, ⟨15,8,false,(223233/500000)⟩, ⟨15,9,true,(464021/1000000)⟩, ⟨31,7,false,(612953/1000000)⟩, ⟨16,8,true,(217489/1000000)⟩, ⟨17,6,true,(164859/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124611/1000000),(82309/200000)), ((62521/500000),(432867/1000000)), ((144969/250000),(174133/200000)), ((144969/250000),(10387/12500)), ((144969/250000),(10387/12500)), ((145783/250000),(21709/25000)), ((164859/250000),(870807/1000000)), ((10049/40000),(612953/1000000)), ((217489/1000000),(223233/500000)), ((464021/1000000),(353249/500000)), ((740939/1000000),1), ((124611/1000000),(471021/1000000)), ((62521/500000),(29633/62500)), ((757503/1000000),1)]
def cutGroup7 : List Cut := [⟨32,0,true,(124611/1000000)⟩, ⟨33,11,true,(124611/1000000)⟩, ⟨19,2,false,(174133/200000)⟩, ⟨20,12,true,(62521/500000)⟩, ⟨21,1,true,(62521/500000)⟩, ⟨22,3,false,(10387/12500)⟩, ⟨22,4,true,(144969/250000)⟩, ⟨24,2,true,(144969/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124727/1000000),(204521/500000)), ((125061/1000000),(421199/1000000)), ((144969/250000),(174133/200000)), ((144969/250000),(10387/12500)), ((144969/250000),(10387/12500)), ((116809/200000),(21709/25000)), ((164859/250000),(870807/1000000)), ((10049/40000),(612953/1000000)), ((217489/1000000),(223233/500000)), ((464021/1000000),(353249/500000)), ((740939/1000000),1), ((124731/1000000),(471021/1000000)), ((125061/1000000),(461031/1000000)), ((757503/1000000),1)]
def cutGroup8 : List Cut := [⟨25,0,true,(124727/1000000)⟩, ⟨26,1,true,(125061/1000000)⟩, ⟨0,0,false,(204521/500000)⟩, ⟨0,5,true,(116809/200000)⟩, ⟨1,12,false,(461031/1000000)⟩, ⟨27,12,true,(125061/1000000)⟩, ⟨28,11,true,(124731/1000000)⟩, ⟨2,1,false,(421199/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124727/1000000),(204521/500000)), ((125061/1000000),(421199/1000000)), ((144969/250000),(173663/200000)), ((294029/500000),(10387/12500)), ((144969/250000),(821509/1000000)), ((116809/200000),(433233/500000)), ((164859/250000),(870807/1000000)), ((252261/1000000),(612953/1000000)), ((217489/1000000),(223233/500000)), ((464021/1000000),(353249/500000)), ((754857/1000000),1), ((124731/1000000),(471021/1000000)), ((125061/1000000),(461031/1000000)), ((760573/1000000),1)]
def cutGroup9 : List Cut := [⟨4,2,false,(173663/200000)⟩, ⟨4,10,true,(754857/1000000)⟩, ⟨5,4,false,(411623/500000)⟩, ⟨6,3,true,(294029/500000)⟩, ⟨7,4,false,(821509/1000000)⟩, ⟨9,5,false,(433233/500000)⟩, ⟨9,13,true,(760573/1000000)⟩, ⟨10,7,true,(252261/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124727/1000000),(204521/500000)), ((125061/1000000),(421199/1000000)), ((144969/250000),(173663/200000)), ((294029/500000),(10387/12500)), ((144969/250000),(821509/1000000)), ((116809/200000),(433233/500000)), ((164859/250000),(429819/500000)), ((252261/1000000),(591361/1000000)), ((218061/1000000),(214093/500000)), ((93931/200000),(347071/500000)), ((754857/1000000),1), ((124731/1000000),(457841/1000000)), ((125061/1000000),(461031/1000000)), ((760573/1000000),1)]
def cutGroup10 : List Cut := [⟨29,6,false,(173663/200000)⟩, ⟨34,6,false,(429819/500000)⟩, ⟨30,11,false,(457841/1000000)⟩, ⟨14,9,false,(347071/500000)⟩, ⟨15,8,false,(214093/500000)⟩, ⟨15,9,true,(93931/200000)⟩, ⟨31,7,false,(591361/1000000)⟩, ⟨16,8,true,(218061/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((1001/8000),(204521/500000)), ((15681/125000),(421199/1000000)), ((144969/250000),(434121/500000)), ((294029/500000),(821509/1000000)), ((144969/250000),(821509/1000000)), ((294029/500000),(433233/500000)), ((168219/250000),(429819/500000)), ((252261/1000000),(591361/1000000)), ((218061/1000000),(214093/500000)), ((93931/200000),(347071/500000)), ((754857/1000000),1), ((1001/8000),(457841/1000000)), ((15681/125000),(461031/1000000)), ((760573/1000000),1)]
def cutGroup11 : List Cut := [⟨17,6,true,(168219/250000)⟩, ⟨18,5,true,(294029/500000)⟩, ⟨32,0,true,(1001/8000)⟩, ⟨33,11,true,(1001/8000)⟩, ⟨19,2,false,(434121/500000)⟩, ⟨20,12,true,(15681/125000)⟩, ⟨21,1,true,(15681/125000)⟩, ⟨22,3,false,(821509/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨22,4,true,(294029/500000)⟩, ⟨24,2,true,(294029/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCQS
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  exact coordinate_bounds p hbox hs hstate48


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-13911069579/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31210016779/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-152482062267/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-81017863959/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-1494927809/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((1709418009/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-50850550841/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-21806046037/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-167863639569/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-153505212923/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2498/15625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((92642545929/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-10662952587/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2935258921/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-13769285219/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (2,6,8) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨139, false, (314389156881/500000000000)⟩, ⟨136, false, (291534701609/500000000000)⟩, ⟨135, false, (420380142743/500000000000)⟩, ⟨347, false, (125117660953/200000000000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨259, false, (696061/1000000)⟩, ⟨249, false, (109319/125000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨123, false, (160901436501/250000000000)⟩, ⟨235, false, (371397/500000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨16, false, (318642447279/500000000000)⟩, ⟨59, false, (4871730939/8000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨48, false, (10881/15625)⟩, ⟨14, false, (741341/1000000)⟩, ⟨45, false, (301321772943/500000000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨34, false, (383581586507/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (125814759937/500000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨349, true, (84918815893/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨125, true, (19874475569/50000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨245, true, (24994273221/100000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (252112647297/1000000000000)⟩, ⟨37, true, (31210016779/250000000000)⟩, ⟨35, true, (294029/500000)⟩, ⟨34, true, (198678227057/500000000000)⟩, ⟨29, true, (11926545213/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (314389156881/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((314389156881/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (291534701609/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((291534701609/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (420380142743/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((420380142743/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (125117660953/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((125117660953/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (420014338247/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((420014338247/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (205971/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((205971/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (696061/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((696061/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (109319/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((109319/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (107603279283/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((107603279283/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (160901436501/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((160901436501/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (371397/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((371397/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (305105978073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((305105978073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (318642447279/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((318642447279/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (4871730939/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((4871730939/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (609018303569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((609018303569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (10881/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((10881/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (741341/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((741341/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (301321772943/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((301321772943/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (321831696261/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((321831696261/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (383581586507/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((383581586507/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (125814759937/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-125814759937/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (79985661753/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-79985661753/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (294029/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-294029/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (84918815893/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-84918815893/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (19874475569/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-19874475569/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (294029/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-294029/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (24994273221/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-24994273221/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (252112647297/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-252112647297/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (31210016779/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31210016779/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (294029/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-294029/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (198678227057/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-198678227057/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (11926545213/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-11926545213/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (146665661/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-146665661/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (22899877373/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-22899877373/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(1,[135, 169]), (-1,[136, 159]), (-1,[139, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (-1,[127, 45]), (1,[247, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(1,[267, 59]), (-1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 6 0 5 7 9
def clause : Clause := [[(-1,[57, 169]), (1,[579, 16]), (-1,[79, 156]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (3,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (7,0,2,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (1,[257, 16]), (-1,[57, 126]), (-1,[27, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,0,2,6,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 23], ⟨467, false, (240179/1000000)⟩⟩, ⟨.polynomial 1, [62, 55, 33], ⟨39, true, (7771/25000)⟩⟩, ⟨.polynomial 2, [7, 38, 32], ⟨346, false, (112971/500000)⟩⟩, ⟨.polynomial 3, [65, 57, 1, 61, 16], ⟨37, true, (137277/1000000)⟩⟩, ⟨.polynomial 4, [73, 46, 66, 57, 23], ⟨235, true, (49537/200000)⟩⟩, ⟨.polynomial 5, [68, 41, 67, 45, 10], ⟨36, true, (222467/1000000)⟩⟩, ⟨.polynomial 6, [59, 42, 1, 46, 11], ⟨236, true, (14863/125000)⟩⟩, ⟨.polynomial 7, [48, 43, 47, 44, 12], ⟨136, true, (289437/1000000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (289437/1000000)⟩, ⟨236, true, (14863/125000)⟩, ⟨36, true, (222467/1000000)⟩, ⟨235, true, (49537/200000)⟩, ⟨37, true, (137277/1000000)⟩, ⟨346, false, (112971/500000)⟩, ⟨39, true, (7771/25000)⟩, ⟨467, false, (240179/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 48, 56, 49, 19], ⟨146, true, (195393/1000000)⟩⟩, ⟨.polynomial 9, [71, 38, 66, 51, 26], ⟨359, true, (43983/200000)⟩⟩, ⟨.polynomial 10, [72, 36, 69, 46, 12], ⟨56, true, (10343/50000)⟩⟩, ⟨.polynomial 11, [73, 36, 69, 48, 25], ⟨357, true, (89799/500000)⟩⟩, ⟨.polynomial 12, [53, 36, 46, 43, 14], ⟨149, true, (129851/1000000)⟩⟩, ⟨.polynomial 13, [54, 36, 48, 4, 14], ⟨147, true, (70929/500000)⟩⟩, ⟨.polynomial 14, [51, 37, 49, 40, 15], ⟨157, true, (13393/100000)⟩⟩, ⟨.polynomial 15, [7, 39, 49, 41, 17], ⟨169, true, (115517/1000000)⟩⟩]
def state1 : List Endpoint := [⟨169, true, (115517/1000000)⟩, ⟨157, true, (13393/100000)⟩, ⟨147, true, (70929/500000)⟩, ⟨149, true, (129851/1000000)⟩, ⟨357, true, (89799/500000)⟩, ⟨56, true, (10343/50000)⟩, ⟨359, true, (43983/200000)⟩, ⟨146, true, (195393/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [46, 85, 52, 84, 56, 83, 21], ⟨26, true, (103743/1000000)⟩⟩, ⟨.polynomial 17, [66, 75, 3, 84, 62, 77, 31], ⟨247, true, (171001/1000000)⟩⟩, ⟨.polynomial 18, [38, 85, 61, 7, 62, 76, 31], ⟨267, true, (102197/1000000)⟩⟩, ⟨.polynomial 19, [11, 77, 42, 81, 54, 8, 33], ⟨367, true, (82793/500000)⟩⟩, ⟨.polynomial 20, [62, 76, 51, 16, 61, 78, 22], ⟨47, true, (133747/1000000)⟩⟩, ⟨.polynomial 21, [63, 67, 52, 14, 58, 69, 25], ⟨256, true, (45103/250000)⟩⟩, ⟨.polynomial 22, [84, 65, 10, 86, 80, 73, 28], ⟨37, true, (28093/200000)⟩⟩, ⟨.polynomial 23, [90, 9, 81, 72, 88, 54, 39], ⟨257, true, (3223/25000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (3223/25000)⟩, ⟨37, true, (28093/200000)⟩, ⟨256, true, (45103/250000)⟩, ⟨47, true, (133747/1000000)⟩, ⟨367, true, (82793/500000)⟩, ⟨267, true, (102197/1000000)⟩, ⟨247, true, (171001/1000000)⟩, ⟨26, true, (103743/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [86, 10, 82, 65, 1, 55, 40], ⟨357, true, (114949/500000)⟩⟩, ⟨.polynomial 25, [94, 55, 87, 73, 92, 65, 35], ⟨46, true, (1691/15625)⟩⟩, ⟨.polynomial 26, [84, 10, 80, 52, 83, 49, 38], ⟨579, true, (94293/1000000)⟩⟩, ⟨.polynomial 27, [14, 7, 61, 55, 65, 50, 31], ⟨679, true, (9409/100000)⟩⟩, ⟨.polynomial 28, [91, 49, 7, 61, 5, 55, 31], ⟨68, true, (19967/200000)⟩⟩, ⟨.polynomial 29, [71, 51, 60, 61, 70, 2, 31], ⟨479, true, (126389/1000000)⟩⟩, ⟨.polynomial 30, [24, 4, 70], ⟨34, true, (423691/1000000)⟩⟩, ⟨.polynomial 31, [89, 87, 16], ⟨15, true, (31993/100000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (31993/100000)⟩, ⟨34, true, (423691/1000000)⟩, ⟨479, true, (126389/1000000)⟩, ⟨68, true, (19967/200000)⟩, ⟨679, true, (9409/100000)⟩, ⟨579, true, (94293/1000000)⟩, ⟨46, true, (1691/15625)⟩, ⟨357, true, (114949/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [90, 86, 5], ⟨59, true, (280293/1000000)⟩⟩, ⟨.polynomial 33, [26, 81, 73], ⟨234, true, (38113/125000)⟩⟩, ⟨.polynomial 34, [16, 77, 4], ⟨249, true, (39039/100000)⟩⟩, ⟨.polynomial 35, [11, 78, 8], ⟨259, true, (316213/1000000)⟩⟩, ⟨.polynomial 36, [17, 79, 8], ⟨269, true, (289287/1000000)⟩⟩, ⟨.polynomial 37, [72, 17, 60], ⟨136, true, (175793/500000)⟩⟩, ⟨.polynomial 38, [4], ⟨123, true, (38113/125000)⟩⟩, ⟨.polynomial 39, [7], ⟨13, true, (31993/100000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (31993/100000)⟩, ⟨123, true, (38113/125000)⟩, ⟨136, true, (175793/500000)⟩, ⟨269, true, (289287/1000000)⟩, ⟨259, true, (316213/1000000)⟩, ⟨249, true, (39039/100000)⟩, ⟨234, true, (38113/125000)⟩, ⟨59, true, (280293/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (31993/100000)⟩, ⟨123, true, (38113/125000)⟩, ⟨136, true, (175793/500000)⟩, ⟨269, true, (289287/1000000)⟩, ⟨259, true, (316213/1000000)⟩, ⟨249, true, (39039/100000)⟩, ⟨234, true, (38113/125000)⟩, ⟨59, true, (280293/1000000)⟩, ⟨15, true, (31993/100000)⟩, ⟨34, true, (423691/1000000)⟩, ⟨68, true, (19967/200000)⟩, ⟨46, true, (1691/15625)⟩, ⟨357, true, (114949/500000)⟩, ⟨257, true, (3223/25000)⟩, ⟨256, true, (45103/250000)⟩, ⟨47, true, (133747/1000000)⟩, ⟨367, true, (82793/500000)⟩, ⟨26, true, (103743/1000000)⟩, ⟨157, true, (13393/100000)⟩, ⟨147, true, (70929/500000)⟩, ⟨149, true, (129851/1000000)⟩, ⟨359, true, (43983/200000)⟩, ⟨146, true, (195393/1000000)⟩, ⟨346, false, (112971/500000)⟩, ⟨467, false, (240179/1000000)⟩, ⟨139, false, (314389156881/500000000000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨259, false, (696061/1000000)⟩, ⟨249, false, (109319/125000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨123, false, (160901436501/250000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨59, false, (4871730939/8000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨48, false, (10881/15625)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨349, true, (84918815893/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (19874475569/50000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨245, true, (24994273221/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 18, 19, 20, 23, 25, 26, 27, 30, 31, 37, 39, 40, 44, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56, 58, 61, 62, 63, 64, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88, 89, 90, 92, 94, 95, 96, 98, 102, 106, 107, 108, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [55], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 41, [57], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [38, 21, 68, 17, 9, 45, 43], ⟨579, true, (128839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [38, 45, 13, 14, 75, 9, 66], ⟨236, true, (61689/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [38, 22, 70, 71, 75, 66, 65], ⟨247, true, (127607/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 23, 71, 72, 16, 49, 27], ⟨467, true, (111983/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [39, 3, 70, 73, 23, 20, 9], ⟨267, true, (143787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [39, 61, 67, 3, 38, 37], ⟨126, false, (348263/500000)⟩⟩]
def state5 : List Endpoint := [⟨126, false, (348263/500000)⟩, ⟨267, true, (143787/1000000)⟩, ⟨467, true, (111983/1000000)⟩, ⟨247, true, (127607/500000)⟩, ⟨236, true, (61689/500000)⟩, ⟨579, true, (128839/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [40, 62, 68, 4, 9, 34], ⟨136, false, (537509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [41, 63, 69, 5, 14, 61], ⟨469, true, (55633/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [42, 64, 70, 6, 69, 61, 55], ⟨156, true, (261413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [43, 65, 71, 7, 15, 32, 54], ⟨569, true, (146361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [42, 31, 70, 7, 16, 55, 53], ⟨579, true, (129783/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [41, 0, 70, 26, 82, 21, 78], ⟨17, true, (123319/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [6, 54, 7, 72, 18, 55, 2], ⟨579, true, (16241/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [42, 59, 65, 69, 87, 86, 85], ⟨26, true, (33439/250000)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (33439/250000)⟩, ⟨579, true, (16241/125000)⟩, ⟨17, true, (123319/1000000)⟩, ⟨579, true, (129783/1000000)⟩, ⟨569, true, (146361/1000000)⟩, ⟨156, true, (261413/1000000)⟩, ⟨469, true, (55633/500000)⟩, ⟨136, false, (537509/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [43, 60, 66, 70, 25, 84], ⟨36, true, (57103/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [44, 61, 67, 71, 18, 78, 76], ⟨126, true, (38973/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [44, 40, 20, 72, 55, 54], ⟨16, false, (636547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [45, 41, 21, 73, 25, 20], ⟨236, true, (16137/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 38, 69, 32, 92, 90, 89], ⟨27, true, (104651/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [12, 61, 37, 70, 77, 66, 65], ⟨457, true, (145813/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 62, 38, 71, 77, 44], ⟨147, true, (153883/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [14, 63, 39, 72, 75, 43, 13], ⟨479, true, (15651/100000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (15651/100000)⟩, ⟨147, true, (153883/1000000)⟩, ⟨457, true, (145813/1000000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨236, true, (16137/100000)⟩, ⟨16, false, (636547/1000000)⟩, ⟨126, true, (38973/100000)⟩, ⟨36, true, (57103/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨479, true, (15651/100000)⟩, ⟨147, true, (153883/1000000)⟩, ⟨457, true, (145813/1000000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨236, true, (16137/100000)⟩, ⟨16, false, (636547/1000000)⟩, ⟨126, true, (38973/100000)⟩, ⟨36, true, (57103/250000)⟩, ⟨26, true, (33439/250000)⟩, ⟨579, true, (16241/125000)⟩, ⟨17, true, (123319/1000000)⟩, ⟨156, true, (261413/1000000)⟩, ⟨136, false, (537509/1000000)⟩, ⟨126, false, (348263/500000)⟩, ⟨467, true, (111983/1000000)⟩, ⟨247, true, (127607/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (31993/100000)⟩, ⟨123, true, (38113/125000)⟩, ⟨136, true, (175793/500000)⟩, ⟨46, true, (1691/15625)⟩, ⟨367, true, (82793/500000)⟩, ⟨346, false, (112971/500000)⟩, ⟨467, false, (240179/1000000)⟩, ⟨139, false, (314389156881/500000000000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨249, false, (109319/125000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 18, 19, 22, 23, 24, 25, 26, 35, 40, 47, 48, 49, 50, 51, 53, 54, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 36, 22, 45, 47, 11], ⟨157, true, (5879/40000)⟩⟩, ⟨.polynomial 42, [51, 26], ⟨349, true, (355857/1000000)⟩⟩, ⟨.polynomial 0, [16, 38], ⟨134, true, (711833/1000000)⟩⟩, ⟨.polynomial 43, [10, 24, 52], ⟨34, true, (107409/250000)⟩⟩, ⟨.polynomial 44, [62, 14, 3], ⟨15, true, (181647/500000)⟩⟩, ⟨.polynomial 45, [9, 58, 54], ⟨234, true, (34737/100000)⟩⟩, ⟨.polynomial 46, [21, 58, 6], ⟨249, true, (126181/250000)⟩⟩, ⟨.polynomial 5, [3, 53, 66, 56, 34], ⟨36, true, (114877/500000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (114877/500000)⟩, ⟨249, true, (126181/250000)⟩, ⟨234, true, (34737/100000)⟩, ⟨15, true, (181647/500000)⟩, ⟨34, true, (107409/250000)⟩, ⟨134, true, (711833/1000000)⟩, ⟨349, true, (355857/1000000)⟩, ⟨157, true, (5879/40000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [2, 28, 27, 57, 34], ⟨236, true, (22393/125000)⟩⟩, ⟨.polynomial 48, [3, 50, 63, 60, 35], ⟨245, true, (32683/125000)⟩⟩, ⟨.polynomial 8, [64, 59, 63, 7, 40], ⟨146, true, (198111/1000000)⟩⟩, ⟨.polynomial 49, [64, 9, 4, 60, 41], ⟨469, true, (131157/1000000)⟩⟩, ⟨.polynomial 50, [71, 53, 7, 63, 28], ⟨45, true, (16941/62500)⟩⟩, ⟨.polynomial 10, [72, 24, 8, 59, 29], ⟨56, true, (32509/125000)⟩⟩, ⟨.polynomial 51, [33, 15, 68, 59, 40], ⟨127, true, (60479/500000)⟩⟩, ⟨.polynomial 12, [12, 52, 59, 56, 31], ⟨149, true, (3843/25000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (3843/25000)⟩, ⟨127, true, (60479/500000)⟩, ⟨56, true, (32509/125000)⟩, ⟨45, true, (16941/62500)⟩, ⟨469, true, (131157/1000000)⟩, ⟨146, true, (198111/1000000)⟩, ⟨245, true, (32683/125000)⟩, ⟨236, true, (22393/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [13, 52, 61, 5, 28], ⟨147, true, (78719/500000)⟩⟩, ⟨.polynomial 19, [37, 75, 53, 76, 62, 3, 48], ⟨367, true, (91601/500000)⟩⟩, ⟨.polynomial 21, [69, 24, 59, 9, 65, 71, 44], ⟨256, true, (228661/1000000)⟩⟩, ⟨.polynomial 52, [6, 64, 21, 37, 77, 16, 35], ⟨47, true, (95741/500000)⟩⟩, ⟨.polynomial 53, [57, 69, 4, 66, 59, 40, 37], ⟨369, true, (90919/500000)⟩⟩, ⟨.polynomial 23, [82, 4, 79, 75, 24, 62, 53], ⟨257, true, (135287/1000000)⟩⟩, ⟨.polynomial 29, [73, 57, 63, 64, 19, 31, 38], ⟨479, true, (184897/1000000)⟩⟩, ⟨.polynomial 30, [15, 44, 72], ⟨34, true, (215489/500000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (215489/500000)⟩, ⟨479, true, (184897/1000000)⟩, ⟨257, true, (135287/1000000)⟩, ⟨369, true, (90919/500000)⟩, ⟨47, true, (95741/500000)⟩, ⟨256, true, (228661/1000000)⟩, ⟨367, true, (91601/500000)⟩, ⟨147, true, (78719/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [4, 34, 7], ⟨14, true, (472239/1000000)⟩⟩, ⟨.polynomial 55, [5, 81, 2], ⟨49, true, (469379/1000000)⟩⟩, ⟨.polynomial 33, [17, 79, 75], ⟨234, true, (45643/125000)⟩⟩, ⟨.polynomial 34, [42, 79, 4], ⟨249, true, (533111/1000000)⟩⟩, ⟨.polynomial 56, [6, 13, 27], ⟨125, true, (20161/50000)⟩⟩, ⟨.polynomial 35, [7, 81, 38], ⟨259, true, (71643/200000)⟩⟩, ⟨.polynomial 57, [79, 9, 18], ⟨349, true, (81199/200000)⟩⟩, ⟨.polynomial 37, [76, 13, 67], ⟨136, true, (184601/500000)⟩⟩]
def state11 : List Endpoint := [⟨136, true, (184601/500000)⟩, ⟨349, true, (81199/200000)⟩, ⟨259, true, (71643/200000)⟩, ⟨125, true, (20161/50000)⟩, ⟨249, true, (533111/1000000)⟩, ⟨234, true, (45643/125000)⟩, ⟨49, true, (469379/1000000)⟩, ⟨14, true, (472239/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [12, 56], ⟨67, true, (73263/500000)⟩⟩, ⟨.polynomial 38, [6], ⟨123, true, (45643/125000)⟩⟩, ⟨.polynomial 39, [29], ⟨13, true, (181647/500000)⟩⟩, ⟨.polynomial 40, [32], ⟨145, false, (288167/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 35, 46, 94, 98, 26, 90], ⟨247, true, (26087/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 36, 47, 95, 45, 18, 43], ⟨267, true, (192061/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 37, 48, 96, 59, 78, 27], ⟨467, true, (28181/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [44, 75, 6, 49, 13, 23, 27], ⟨479, true, (37153/200000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (37153/200000)⟩, ⟨467, true, (28181/250000)⟩, ⟨267, true, (192061/1000000)⟩, ⟨247, true, (26087/100000)⟩, ⟨145, false, (288167/1000000)⟩, ⟨13, true, (181647/500000)⟩, ⟨123, true, (45643/125000)⟩, ⟨67, true, (73263/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨479, true, (37153/200000)⟩, ⟨467, true, (28181/250000)⟩, ⟨267, true, (192061/1000000)⟩, ⟨247, true, (26087/100000)⟩, ⟨145, false, (288167/1000000)⟩, ⟨13, true, (181647/500000)⟩, ⟨123, true, (45643/125000)⟩, ⟨136, true, (184601/500000)⟩, ⟨349, true, (81199/200000)⟩, ⟨259, true, (71643/200000)⟩, ⟨125, true, (20161/50000)⟩, ⟨249, true, (533111/1000000)⟩, ⟨234, true, (45643/125000)⟩, ⟨14, true, (472239/1000000)⟩, ⟨34, true, (215489/500000)⟩, ⟨369, true, (90919/500000)⟩, ⟨367, true, (91601/500000)⟩, ⟨147, true, (78719/500000)⟩, ⟨149, true, (3843/25000)⟩, ⟨127, true, (60479/500000)⟩, ⟨45, true, (16941/62500)⟩, ⟨146, true, (198111/1000000)⟩, ⟨236, true, (22393/125000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨249, false, (109319/125000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 19, 22, 23, 24, 25, 27, 29, 31, 43, 48, 53, 56, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [33, 51, 54, 22, 61, 59, 20], ⟨56, true, (16923/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [34, 52, 55, 23, 7, 30], ⟨136, false, (66041/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [35, 53, 56, 24, 13, 10], ⟨469, true, (229/1600)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [36, 54, 57, 25, 13, 52, 47], ⟨156, true, (131143/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [36, 21, 23, 7, 13, 46, 44], ⟨579, true, (28301/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [36, 5, 58, 8, 65, 18, 62], ⟨17, true, (8333/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [31, 45, 8, 25, 17, 24, 3], ⟨479, true, (198117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [37, 50, 55, 58, 21, 66], ⟨36, true, (230057/1000000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (230057/1000000)⟩, ⟨479, true, (198117/1000000)⟩, ⟨17, true, (8333/62500)⟩, ⟨579, true, (28301/200000)⟩, ⟨156, true, (131143/500000)⟩, ⟨469, true, (229/1600)⟩, ⟨136, false, (66041/125000)⟩, ⟨56, true, (16923/62500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [38, 51, 56, 59, 14, 63, 18], ⟨126, true, (84813/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [38, 30, 16, 60, 21, 15], ⟨236, true, (20091/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 49, 26, 57, 16, 1], ⟨127, true, (69461/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [9, 50, 27, 58, 63, 55, 54], ⟨457, true, (148963/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 51, 28, 59, 61, 8], ⟨157, true, (149683/1000000)⟩⟩, ⟨.polynomial 0, [14, 52], ⟨134, true, (356287/500000)⟩⟩, ⟨.polynomial 43, [6, 41, 65], ⟨34, true, (431281/1000000)⟩⟩, ⟨.polynomial 44, [73, 9, 2], ⟨15, true, (376011/1000000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (376011/1000000)⟩, ⟨34, true, (431281/1000000)⟩, ⟨134, true, (356287/500000)⟩, ⟨157, true, (149683/1000000)⟩, ⟨457, true, (148963/1000000)⟩, ⟨127, true, (69461/500000)⟩, ⟨236, true, (20091/100000)⟩, ⟨126, true, (84813/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 45, [6, 70, 67], ⟨234, true, (38691/100000)⟩⟩, ⟨.polynomial 46, [20, 70, 10], ⟨249, true, (551987/1000000)⟩⟩, ⟨.polynomial 59, [69, 33, 15], ⟨349, true, (417963/1000000)⟩⟩, ⟨.polynomial 5, [4, 67, 78, 70, 49], ⟨36, true, (1841/8000)⟩⟩, ⟨.polynomial 47, [3, 27, 26, 71, 49], ⟨236, true, (52619/250000)⟩⟩, ⟨.polynomial 48, [4, 65, 76, 73, 50], ⟨245, true, (134497/500000)⟩⟩, ⟨.polynomial 8, [77, 73, 76, 8, 55], ⟨146, true, (12389/62500)⟩⟩, ⟨.polynomial 49, [77, 4, 5, 74, 56], ⟨469, true, (73913/500000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (73913/500000)⟩, ⟨146, true, (12389/62500)⟩, ⟨245, true, (134497/500000)⟩, ⟨236, true, (52619/250000)⟩, ⟨36, true, (1841/8000)⟩, ⟨349, true, (417963/1000000)⟩, ⟨249, true, (551987/1000000)⟩, ⟨234, true, (38691/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 50, [83, 68, 8, 76, 50], ⟨45, true, (275977/1000000)⟩⟩, ⟨.polynomial 12, [11, 65, 71, 69, 51], ⟨149, true, (19227/125000)⟩⟩, ⟨.polynomial 13, [12, 65, 73, 3, 24], ⟨147, true, (6413/40000)⟩⟩, ⟨.polynomial 19, [34, 85, 66, 86, 74, 26, 61], ⟨367, true, (7501/40000)⟩⟩, ⟨.polynomial 21, [80, 19, 72, 7, 77, 82, 57], ⟨256, true, (246031/1000000)⟩⟩, ⟨.polynomial 52, [4, 76, 17, 34, 87, 15, 55], ⟨47, true, (202569/1000000)⟩⟩, ⟨.polynomial 53, [70, 81, 4, 78, 72, 37, 34], ⟨369, true, (198807/1000000)⟩⟩, ⟨.polynomial 23, [92, 4, 89, 86, 54, 75, 66], ⟨257, true, (136001/1000000)⟩⟩]
def state16 : List Endpoint := [⟨257, true, (136001/1000000)⟩, ⟨369, true, (198807/1000000)⟩, ⟨47, true, (202569/1000000)⟩, ⟨256, true, (246031/1000000)⟩, ⟨367, true, (7501/40000)⟩, ⟨147, true, (6413/40000)⟩, ⟨149, true, (19227/125000)⟩, ⟨45, true, (275977/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨257, true, (136001/1000000)⟩, ⟨369, true, (198807/1000000)⟩, ⟨47, true, (202569/1000000)⟩, ⟨256, true, (246031/1000000)⟩, ⟨367, true, (7501/40000)⟩, ⟨147, true, (6413/40000)⟩, ⟨149, true, (19227/125000)⟩, ⟨45, true, (275977/1000000)⟩, ⟨469, true, (73913/500000)⟩, ⟨146, true, (12389/62500)⟩, ⟨245, true, (134497/500000)⟩, ⟨236, true, (52619/250000)⟩, ⟨36, true, (1841/8000)⟩, ⟨249, true, (551987/1000000)⟩, ⟨15, true, (376011/1000000)⟩, ⟨134, true, (356287/500000)⟩, ⟨157, true, (149683/1000000)⟩, ⟨127, true, (69461/500000)⟩, ⟨126, true, (84813/200000)⟩, ⟨17, true, (8333/62500)⟩, ⟨579, true, (28301/200000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 21, 23, 26, 27, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 30, [12, 25, 48], ⟨34, true, (431349/1000000)⟩⟩, ⟨.polynomial 54, [3, 20, 6], ⟨14, true, (248111/500000)⟩⟩, ⟨.polynomial 33, [13, 53, 50], ⟨234, true, (99119/250000)⟩⟩, ⟨.polynomial 56, [3, 20, 19], ⟨125, true, (212303/500000)⟩⟩, ⟨.polynomial 35, [4, 54, 24], ⟨259, true, (185253/500000)⟩⟩, ⟨.polynomial 57, [53, 6, 13], ⟨349, true, (439633/1000000)⟩⟩, ⟨.polynomial 37, [50, 10, 42], ⟨136, true, (14941/40000)⟩⟩, ⟨.polynomial 38, [4], ⟨123, true, (99119/250000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (99119/250000)⟩, ⟨136, true, (14941/40000)⟩, ⟨349, true, (439633/1000000)⟩, ⟨259, true, (185253/500000)⟩, ⟨125, true, (212303/500000)⟩, ⟨234, true, (99119/250000)⟩, ⟨14, true, (248111/500000)⟩, ⟨34, true, (431349/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [22], ⟨13, true, (376011/1000000)⟩⟩, ⟨.polynomial 40, [24], ⟨145, false, (143713/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [41, 26, 29, 65, 69, 20, 62], ⟨247, true, (52761/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [42, 27, 30, 66, 33, 14, 29], ⟨267, true, (202667/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [43, 28, 31, 67, 37, 52, 21], ⟨467, true, (112809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [43, 61, 64, 24, 71, 69, 20], ⟨56, true, (27697/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [44, 62, 65, 25, 6, 41], ⟨136, false, (523553/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [45, 63, 66, 26, 28, 9], ⟨469, true, (18891/125000)⟩⟩]
def state18 : List Endpoint := [⟨469, true, (18891/125000)⟩, ⟨136, false, (523553/1000000)⟩, ⟨56, true, (27697/100000)⟩, ⟨467, true, (112809/1000000)⟩, ⟨267, true, (202667/1000000)⟩, ⟨247, true, (52761/200000)⟩, ⟨145, false, (143713/500000)⟩, ⟨13, true, (376011/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [46, 64, 67, 27, 12, 62, 57], ⟨156, true, (132773/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 22, 34, 6, 12, 56, 54], ⟨579, true, (36171/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [41, 54, 6, 35, 31, 24, 2], ⟨479, true, (25679/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [47, 59, 64, 67, 10, 17, 33], ⟨16, true, (403149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [48, 60, 65, 68, 12, 72, 16], ⟨126, true, (223039/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [48, 30, 14, 69, 20, 12], ⟨36, true, (23343/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [49, 31, 15, 70, 19, 14], ⟨236, true, (22019/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 59, 27, 67, 14, 3], ⟨17, true, (34601/250000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (34601/250000)⟩, ⟨236, true, (22019/100000)⟩, ⟨36, true, (23343/100000)⟩, ⟨126, true, (223039/500000)⟩, ⟨16, true, (403149/1000000)⟩, ⟨479, true, (25679/125000)⟩, ⟨579, true, (36171/250000)⟩, ⟨156, true, (132773/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 60, 28, 68, 16, 3], ⟨127, true, (4677/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [10, 61, 29, 69, 74, 66, 65], ⟨457, true, (150027/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 62, 30, 70, 72, 9], ⟨157, true, (151627/1000000)⟩⟩, ⟨.polynomial 0, [14, 63], ⟨134, true, (712659/1000000)⟩⟩, ⟨.polynomial 43, [6, 53, 76], ⟨34, true, (217327/500000)⟩⟩, ⟨.polynomial 44, [84, 5, 2], ⟨15, true, (383031/1000000)⟩⟩, ⟨.polynomial 45, [7, 81, 78], ⟨234, true, (40619/100000)⟩⟩, ⟨.polynomial 46, [20, 81, 12], ⟨249, true, (562237/1000000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (562237/1000000)⟩, ⟨234, true, (40619/100000)⟩, ⟨15, true, (383031/1000000)⟩, ⟨34, true, (217327/500000)⟩, ⟨134, true, (712659/1000000)⟩, ⟨157, true, (151627/1000000)⟩, ⟨457, true, (150027/1000000)⟩, ⟨127, true, (4677/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨249, true, (562237/1000000)⟩, ⟨234, true, (40619/100000)⟩, ⟨15, true, (383031/1000000)⟩, ⟨34, true, (217327/500000)⟩, ⟨134, true, (712659/1000000)⟩, ⟨157, true, (151627/1000000)⟩, ⟨457, true, (150027/1000000)⟩, ⟨127, true, (4677/31250)⟩, ⟨17, true, (34601/250000)⟩, ⟨126, true, (223039/500000)⟩, ⟨579, true, (36171/250000)⟩, ⟨469, true, (18891/125000)⟩, ⟨136, false, (523553/1000000)⟩, ⟨56, true, (27697/100000)⟩, ⟨145, false, (143713/500000)⟩, ⟨13, true, (376011/1000000)⟩, ⟨123, true, (99119/250000)⟩, ⟨136, true, (14941/40000)⟩, ⟨369, true, (198807/1000000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 16, 17, 18, 22, 23, 24, 25, 33, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [46, 18, 11], ⟨349, true, (88587/200000)⟩⟩, ⟨.polynomial 60, [4, 18, 16, 47, 26], ⟨36, true, (2349/10000)⟩⟩, ⟨.polynomial 47, [3, 19, 18, 48, 27], ⟨236, true, (224509/1000000)⟩⟩, ⟨.polynomial 48, [4, 42, 53, 50, 28], ⟨245, true, (54533/200000)⟩⟩, ⟨.polynomial 8, [54, 50, 53, 8, 32], ⟨146, true, (198237/1000000)⟩⟩, ⟨.polynomial 49, [54, 4, 5, 51, 33], ⟨469, true, (76597/500000)⟩⟩, ⟨.polynomial 50, [60, 45, 8, 53, 28], ⟨45, true, (278693/1000000)⟩⟩, ⟨.polynomial 61, [54, 42, 51, 44, 21], ⟨359, true, (140273/500000)⟩⟩]
def state21 : List Endpoint := [⟨359, true, (140273/500000)⟩, ⟨45, true, (278693/1000000)⟩, ⟨469, true, (76597/500000)⟩, ⟨146, true, (198237/1000000)⟩, ⟨245, true, (54533/200000)⟩, ⟨236, true, (224509/1000000)⟩, ⟨36, true, (2349/10000)⟩, ⟨349, true, (88587/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [12, 43, 49, 47, 30], ⟨149, true, (153827/1000000)⟩⟩, ⟨.polynomial 13, [13, 43, 51, 4, 21], ⟨147, true, (40451/250000)⟩⟩, ⟨.polynomial 19, [27, 63, 44, 64, 52, 23, 39], ⟨367, true, (47283/250000)⟩⟩, ⟨.polynomial 21, [58, 20, 50, 8, 55, 60, 36], ⟨256, true, (51203/200000)⟩⟩, ⟨.polynomial 52, [5, 54, 18, 27, 65, 16, 34], ⟨47, true, (206113/1000000)⟩⟩, ⟨.polynomial 53, [48, 59, 4, 56, 50, 30, 27], ⟨369, true, (100361/500000)⟩⟩, ⟨.polynomial 23, [70, 4, 67, 64, 33, 53, 44], ⟨257, true, (68183/500000)⟩⟩, ⟨.polynomial 30, [13, 38, 61], ⟨34, true, (109031/250000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (109031/250000)⟩, ⟨257, true, (68183/500000)⟩, ⟨369, true, (100361/500000)⟩, ⟨47, true, (206113/1000000)⟩, ⟨256, true, (51203/200000)⟩, ⟨367, true, (47283/250000)⟩, ⟨147, true, (40451/250000)⟩, ⟨149, true, (153827/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 54, [3, 24, 6], ⟨14, true, (506321/1000000)⟩⟩, ⟨.polynomial 33, [14, 66, 63], ⟨234, true, (410509/1000000)⟩⟩, ⟨.polynomial 56, [3, 25, 23], ⟨125, true, (437657/1000000)⟩⟩, ⟨.polynomial 35, [4, 67, 29], ⟨259, true, (7481/20000)⟩⟩, ⟨.polynomial 57, [66, 6, 14], ⟨349, true, (111729/250000)⟩⟩, ⟨.polynomial 37, [63, 10, 55], ⟨136, true, (93783/250000)⟩⟩, ⟨.polynomial 38, [4], ⟨123, true, (410509/1000000)⟩⟩, ⟨.polynomial 39, [25], ⟨13, true, (383031/1000000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (383031/1000000)⟩, ⟨123, true, (410509/1000000)⟩, ⟨136, true, (93783/250000)⟩, ⟨349, true, (111729/250000)⟩, ⟨259, true, (7481/20000)⟩, ⟨125, true, (437657/1000000)⟩, ⟨234, true, (410509/1000000)⟩, ⟨14, true, (506321/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [28], ⟨145, false, (287341/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [54, 30, 33, 78, 82, 21, 75], ⟨247, true, (132677/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 31, 34, 79, 46, 14, 35], ⟨267, true, (209233/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 32, 35, 80, 50, 65, 22], ⟨467, true, (5643/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [56, 74, 77, 25, 84, 82, 21], ⟨56, true, (280099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [57, 75, 78, 26, 6, 54], ⟨136, false, (260707/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [58, 76, 79, 27, 30, 9], ⟨469, true, (153801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 77, 80, 28, 12, 75, 70], ⟨156, true, (53507/200000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (53507/200000)⟩, ⟨469, true, (153801/1000000)⟩, ⟨136, false, (260707/500000)⟩, ⟨56, true, (280099/1000000)⟩, ⟨467, true, (5643/50000)⟩, ⟨267, true, (209233/1000000)⟩, ⟨247, true, (132677/500000)⟩, ⟨145, false, (287341/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [60, 78, 81, 29, 12, 24, 69], ⟨569, true, (2569/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [54, 67, 6, 40, 33, 24, 2], ⟨479, true, (208343/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [55, 68, 7, 41, 14, 69, 1], ⟨579, true, (145871/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [61, 73, 78, 81, 11, 18, 37], ⟨16, true, (25679/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [62, 74, 79, 82, 13, 86, 17], ⟨126, true, (456721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [62, 32, 15, 83, 21, 13], ⟨36, true, (47433/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [63, 33, 16, 84, 69, 68], ⟨16, false, (79527/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [64, 34, 17, 85, 21, 16], ⟨236, true, (7149/31250)⟩⟩]
def state25 : List Endpoint := [⟨236, true, (7149/31250)⟩, ⟨16, false, (79527/125000)⟩, ⟨36, true, (47433/200000)⟩, ⟨126, true, (456721/1000000)⟩, ⟨16, true, (25679/62500)⟩, ⟨579, true, (145871/1000000)⟩, ⟨479, true, (208343/1000000)⟩, ⟨569, true, (2569/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨236, true, (7149/31250)⟩, ⟨16, false, (79527/125000)⟩, ⟨36, true, (47433/200000)⟩, ⟨126, true, (456721/1000000)⟩, ⟨16, true, (25679/62500)⟩, ⟨579, true, (145871/1000000)⟩, ⟨479, true, (208343/1000000)⟩, ⟨156, true, (53507/200000)⟩, ⟨469, true, (153801/1000000)⟩, ⟨136, false, (260707/500000)⟩, ⟨56, true, (280099/1000000)⟩, ⟨467, true, (5643/50000)⟩, ⟨267, true, (209233/1000000)⟩, ⟨247, true, (132677/500000)⟩, ⟨145, false, (287341/1000000)⟩, ⟨13, true, (383031/1000000)⟩, ⟨123, true, (410509/1000000)⟩, ⟨136, true, (93783/250000)⟩, ⟨369, true, (100361/500000)⟩, ⟨367, true, (47283/250000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 26, 29, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [9, 35, 19, 43, 15, 4], ⟨17, true, (177/1250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 36, 20, 44, 17, 4], ⟨127, true, (3867/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [11, 37, 21, 45, 50, 42, 41], ⟨457, true, (150467/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 38, 22, 46, 48, 10], ⟨157, true, (38151/250000)⟩⟩, ⟨.polynomial 0, [15, 39], ⟨134, true, (71271/100000)⟩⟩, ⟨.polynomial 43, [7, 29, 52], ⟨34, true, (438389/1000000)⟩⟩, ⟨.polynomial 44, [60, 5, 2], ⟨15, true, (96801/250000)⟩⟩, ⟨.polynomial 45, [7, 57, 54], ⟨234, true, (25923/62500)⟩⟩]
def state26 : List Endpoint := [⟨234, true, (25923/62500)⟩, ⟨15, true, (96801/250000)⟩, ⟨34, true, (438389/1000000)⟩, ⟨134, true, (71271/100000)⟩, ⟨157, true, (38151/250000)⟩, ⟨457, true, (150467/1000000)⟩, ⟨127, true, (3867/25000)⟩, ⟨17, true, (177/1250)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 46, [21, 57, 14], ⟨249, true, (566697/1000000)⟩⟩, ⟨.polynomial 62, [7, 21, 44], ⟨126, true, (456913/1000000)⟩⟩, ⟨.polynomial 59, [57, 28, 18], ⟨349, true, (447523/1000000)⟩⟩, ⟨.polynomial 60, [5, 28, 26, 58, 37], ⟨36, true, (238177/1000000)⟩⟩, ⟨.polynomial 47, [4, 29, 28, 59, 38], ⟨236, true, (23067/100000)⟩⟩, ⟨.polynomial 48, [5, 53, 64, 61, 39], ⟨245, true, (274299/1000000)⟩⟩, ⟨.polynomial 8, [65, 61, 64, 9, 43], ⟨146, true, (49561/250000)⟩⟩, ⟨.polynomial 49, [65, 4, 6, 62, 44], ⟨469, true, (154573/1000000)⟩⟩]
def state27 : List Endpoint := [⟨469, true, (154573/1000000)⟩, ⟨146, true, (49561/250000)⟩, ⟨245, true, (274299/1000000)⟩, ⟨236, true, (23067/100000)⟩, ⟨36, true, (238177/1000000)⟩, ⟨349, true, (447523/1000000)⟩, ⟨126, true, (456913/1000000)⟩, ⟨249, true, (566697/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [71, 56, 9, 64, 39], ⟨45, true, (70077/250000)⟩⟩, ⟨.polynomial 61, [65, 53, 62, 55, 31], ⟨359, true, (280629/1000000)⟩⟩, ⟨.polynomial 63, [34, 53, 8, 61, 27], ⟨127, true, (77357/500000)⟩⟩, ⟨.polynomial 12, [14, 55, 61, 59, 42], ⟨149, true, (153833/1000000)⟩⟩, ⟨.polynomial 13, [15, 55, 63, 5, 29], ⟨147, true, (81239/500000)⟩⟩, ⟨.polynomial 19, [38, 75, 56, 76, 64, 31, 51], ⟨367, true, (5933/31250)⟩⟩, ⟨.polynomial 21, [70, 12, 62, 9, 67, 72, 48], ⟨256, true, (260787/1000000)⟩⟩, ⟨.polynomial 52, [6, 66, 20, 38, 77, 18, 46], ⟨47, true, (104011/500000)⟩⟩]
def state28 : List Endpoint := [⟨47, true, (104011/500000)⟩, ⟨256, true, (260787/1000000)⟩, ⟨367, true, (5933/31250)⟩, ⟨147, true, (81239/500000)⟩, ⟨149, true, (153833/1000000)⟩, ⟨127, true, (77357/500000)⟩, ⟨359, true, (280629/1000000)⟩, ⟨45, true, (70077/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 53, [60, 71, 4, 68, 62, 41, 38], ⟨369, true, (201303/1000000)⟩⟩, ⟨.polynomial 64, [82, 60, 79, 15, 45, 32, 26], ⟨257, true, (27519/200000)⟩⟩, ⟨.polynomial 30, [14, 50, 73], ⟨34, true, (439401/1000000)⟩⟩, ⟨.polynomial 54, [3, 26, 6], ⟨14, true, (5121/10000)⟩⟩, ⟨.polynomial 33, [15, 78, 75], ⟨234, true, (41667/100000)⟩⟩, ⟨.polynomial 56, [3, 10, 25], ⟨125, true, (444913/1000000)⟩⟩, ⟨.polynomial 35, [4, 79, 35], ⟨259, true, (188233/500000)⟩⟩, ⟨.polynomial 65, [12, 43, 66], ⟨126, true, (456947/1000000)⟩⟩]
def state29 : List Endpoint := [⟨126, true, (456947/1000000)⟩, ⟨259, true, (188233/500000)⟩, ⟨125, true, (444913/1000000)⟩, ⟨234, true, (41667/100000)⟩, ⟨14, true, (5121/10000)⟩, ⟨34, true, (439401/1000000)⟩, ⟨257, true, (27519/200000)⟩, ⟨369, true, (201303/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [79, 7, 16], ⟨349, true, (112219/250000)⟩⟩, ⟨.polynomial 37, [76, 11, 68], ⟨136, true, (23491/62500)⟩⟩, ⟨.polynomial 38, [5], ⟨123, true, (41667/100000)⟩⟩, ⟨.polynomial 39, [28], ⟨13, true, (96801/250000)⟩⟩, ⟨.polynomial 40, [31], ⟨145, false, (28729/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 33, 36, 91, 95, 23, 88], ⟨247, true, (66551/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 34, 37, 92, 59, 15, 6], ⟨267, true, (53161/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 35, 38, 93, 63, 78, 24], ⟨467, true, (22577/200000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (22577/200000)⟩, ⟨267, true, (53161/250000)⟩, ⟨247, true, (66551/250000)⟩, ⟨145, false, (28729/100000)⟩, ⟨13, true, (96801/250000)⟩, ⟨123, true, (41667/100000)⟩, ⟨136, true, (23491/62500)⟩, ⟨349, true, (112219/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨467, true, (22577/200000)⟩, ⟨267, true, (53161/250000)⟩, ⟨247, true, (66551/250000)⟩, ⟨145, false, (28729/100000)⟩, ⟨13, true, (96801/250000)⟩, ⟨123, true, (41667/100000)⟩, ⟨136, true, (23491/62500)⟩, ⟨349, true, (112219/250000)⟩, ⟨259, true, (188233/500000)⟩, ⟨125, true, (444913/1000000)⟩, ⟨234, true, (41667/100000)⟩, ⟨14, true, (5121/10000)⟩, ⟨34, true, (439401/1000000)⟩, ⟨369, true, (201303/1000000)⟩, ⟨367, true, (5933/31250)⟩, ⟨149, true, (153833/1000000)⟩, ⟨127, true, (77357/500000)⟩, ⟨359, true, (280629/1000000)⟩, ⟨45, true, (70077/250000)⟩, ⟨146, true, (49561/250000)⟩, ⟨236, true, (23067/100000)⟩, ⟨249, true, (566697/1000000)⟩, ⟨15, true, (96801/250000)⟩, ⟨16, false, (79527/125000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 20, 21, 22, 23, 25, 27, 31, 33, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [33, 51, 54, 20, 61, 59, 18], ⟨56, true, (281673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [34, 52, 55, 21, 6, 31], ⟨136, false, (20819/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [35, 53, 56, 22, 23, 9], ⟨469, true, (154779/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [36, 54, 57, 23, 12, 52, 47], ⟨156, true, (268641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [37, 55, 58, 24, 12, 21, 46], ⟨569, true, (164797/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [31, 44, 6, 21, 26, 20, 2], ⟨479, true, (13073/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [32, 45, 7, 22, 14, 46, 1], ⟨579, true, (36699/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [38, 50, 55, 58, 11, 18, 29], ⟨16, true, (2077/5000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (2077/5000)⟩, ⟨579, true, (36699/250000)⟩, ⟨479, true, (13073/62500)⟩, ⟨569, true, (164797/1000000)⟩, ⟨156, true, (268641/1000000)⟩, ⟨469, true, (154779/1000000)⟩, ⟨136, false, (20819/40000)⟩, ⟨56, true, (281673/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [39, 51, 56, 59, 13, 63, 17], ⟨126, true, (230869/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [39, 28, 15, 60, 21, 13], ⟨36, true, (239469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [40, 29, 16, 61, 20, 15], ⟨236, true, (232561/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [9, 50, 25, 58, 15, 3], ⟨17, true, (143411/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 51, 26, 59, 17, 3], ⟨127, true, (39239/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [11, 52, 27, 60, 65, 57, 56], ⟨457, true, (18833/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 53, 28, 61, 63, 10], ⟨157, true, (153077/1000000)⟩⟩, ⟨.polynomial 0, [15, 54], ⟨134, true, (142547/200000)⟩⟩]
def state32 : List Endpoint := [⟨134, true, (142547/200000)⟩, ⟨157, true, (153077/1000000)⟩, ⟨457, true, (18833/125000)⟩, ⟨127, true, (39239/250000)⟩, ⟨17, true, (143411/1000000)⟩, ⟨236, true, (232561/1000000)⟩, ⟨36, true, (239469/1000000)⟩, ⟨126, true, (230869/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 43, [6, 44, 67], ⟨34, true, (440693/1000000)⟩⟩, ⟨.polynomial 44, [75, 5, 2], ⟨15, true, (24343/62500)⟩⟩, ⟨.polynomial 45, [7, 72, 69], ⟨234, true, (418561/1000000)⟩⟩, ⟨.polynomial 46, [21, 72, 13], ⟨249, true, (142093/250000)⟩⟩, ⟨.polynomial 62, [7, 21, 59], ⟨126, true, (2313/5000)⟩⟩, ⟨.polynomial 59, [72, 34, 18], ⟨349, true, (224541/500000)⟩⟩, ⟨.polynomial 60, [5, 28, 26, 73, 52], ⟨36, true, (240047/1000000)⟩⟩, ⟨.polynomial 47, [4, 29, 28, 74, 53], ⟨236, true, (233407/1000000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (233407/1000000)⟩, ⟨36, true, (240047/1000000)⟩, ⟨349, true, (224541/500000)⟩, ⟨126, true, (2313/5000)⟩, ⟨249, true, (142093/250000)⟩, ⟨234, true, (418561/1000000)⟩, ⟨15, true, (24343/62500)⟩, ⟨34, true, (440693/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [5, 68, 79, 76, 54], ⟨245, true, (275021/1000000)⟩⟩, ⟨.polynomial 8, [80, 76, 79, 9, 58], ⟨146, true, (24781/125000)⟩⟩, ⟨.polynomial 49, [80, 4, 6, 77, 59], ⟨469, true, (77533/500000)⟩⟩, ⟨.polynomial 50, [86, 71, 9, 79, 54], ⟨45, true, (35149/125000)⟩⟩, ⟨.polynomial 61, [80, 68, 77, 70, 31], ⟨359, true, (280679/1000000)⟩⟩, ⟨.polynomial 63, [34, 68, 8, 76, 27], ⟨127, true, (15711/100000)⟩⟩, ⟨.polynomial 12, [14, 70, 76, 74, 57], ⟨149, true, (38459/250000)⟩⟩, ⟨.polynomial 13, [15, 70, 78, 5, 29], ⟨147, true, (162777/1000000)⟩⟩]
def state34 : List Endpoint := [⟨147, true, (162777/1000000)⟩, ⟨149, true, (38459/250000)⟩, ⟨127, true, (15711/100000)⟩, ⟨359, true, (280679/1000000)⟩, ⟨45, true, (35149/125000)⟩, ⟨469, true, (77533/500000)⟩, ⟨146, true, (24781/125000)⟩, ⟨245, true, (275021/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [38, 90, 71, 91, 79, 31, 66], ⟨367, true, (190207/1000000)⟩⟩, ⟨.polynomial 21, [85, 12, 77, 9, 82, 87, 63], ⟨256, true, (263197/1000000)⟩⟩, ⟨.polynomial 52, [6, 81, 20, 38, 92, 18, 61], ⟨47, true, (52279/250000)⟩⟩, ⟨.polynomial 53, [75, 86, 4, 83, 77, 41, 38], ⟨369, true, (100787/500000)⟩⟩, ⟨.polynomial 64, [97, 75, 94, 15, 60, 32, 59], ⟨257, true, (8663/62500)⟩⟩, ⟨.polynomial 30, [14, 65, 88], ⟨34, true, (441271/1000000)⟩⟩, ⟨.polynomial 54, [3, 26, 6], ⟨14, true, (64413/125000)⟩⟩, ⟨.polynomial 33, [15, 93, 90], ⟨234, true, (419407/1000000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (419407/1000000)⟩, ⟨14, true, (64413/125000)⟩, ⟨34, true, (441271/1000000)⟩, ⟨257, true, (8663/62500)⟩, ⟨369, true, (100787/500000)⟩, ⟨47, true, (52279/250000)⟩, ⟨256, true, (263197/1000000)⟩, ⟨367, true, (190207/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨234, true, (419407/1000000)⟩, ⟨14, true, (64413/125000)⟩, ⟨34, true, (441271/1000000)⟩, ⟨257, true, (8663/62500)⟩, ⟨369, true, (100787/500000)⟩, ⟨256, true, (263197/1000000)⟩, ⟨367, true, (190207/1000000)⟩, ⟨149, true, (38459/250000)⟩, ⟨127, true, (15711/100000)⟩, ⟨359, true, (280679/1000000)⟩, ⟨45, true, (35149/125000)⟩, ⟨469, true, (77533/500000)⟩, ⟨146, true, (24781/125000)⟩, ⟨245, true, (275021/1000000)⟩, ⟨236, true, (233407/1000000)⟩, ⟨249, true, (142093/250000)⟩, ⟨15, true, (24343/62500)⟩, ⟨134, true, (142547/200000)⟩, ⟨157, true, (153077/1000000)⟩, ⟨17, true, (143411/1000000)⟩, ⟨579, true, (36699/250000)⟩, ⟨267, true, (53161/250000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 24, 25, 28, 33, 41, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 56, [3, 8, 18], ⟨125, true, (89759/200000)⟩⟩, ⟨.polynomial 35, [4, 52, 21], ⟨259, true, (94601/250000)⟩⟩, ⟨.polynomial 65, [10, 23, 39], ⟨126, true, (231377/500000)⟩⟩, ⟨.polynomial 57, [52, 7, 14], ⟨349, true, (11241/25000)⟩⟩, ⟨.polynomial 37, [49, 10, 41], ⟨136, true, (376207/1000000)⟩⟩, ⟨.polynomial 38, [5], ⟨123, true, (419407/1000000)⟩⟩, ⟨.polynomial 39, [22], ⟨13, true, (24343/62500)⟩⟩, ⟨.polynomial 40, [24], ⟨145, false, (57453/200000)⟩⟩]
def state36 : List Endpoint := [⟨145, false, (57453/200000)⟩, ⟨13, true, (24343/62500)⟩, ⟨123, true, (419407/1000000)⟩, ⟨136, true, (376207/1000000)⟩, ⟨349, true, (11241/25000)⟩, ⟨126, true, (231377/500000)⟩, ⟨259, true, (94601/250000)⟩, ⟨125, true, (89759/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [40, 26, 27, 64, 68, 21, 61], ⟨247, true, (53329/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 27, 28, 65, 32, 14, 6], ⟨267, true, (53619/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 28, 29, 66, 36, 51, 22], ⟨467, true, (56449/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [42, 60, 63, 25, 70, 68, 21], ⟨56, true, (141223/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [43, 61, 64, 26, 6, 40], ⟨136, false, (260029/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [44, 62, 65, 27, 28, 9], ⟨469, true, (155151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [45, 63, 66, 28, 13, 61, 56], ⟨156, true, (16827/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [46, 64, 67, 29, 13, 24, 55], ⟨569, true, (1651/10000)⟩⟩]
def state37 : List Endpoint := [⟨569, true, (1651/10000)⟩, ⟨156, true, (16827/62500)⟩, ⟨469, true, (155151/1000000)⟩, ⟨136, false, (260029/500000)⟩, ⟨56, true, (141223/500000)⟩, ⟨467, true, (56449/500000)⟩, ⟨267, true, (53619/250000)⟩, ⟨247, true, (53329/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [40, 53, 6, 24, 31, 23, 2], ⟨479, true, (209481/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [41, 54, 7, 25, 15, 55, 1], ⟨579, true, (14737/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [47, 59, 64, 67, 11, 19, 34], ⟨16, true, (104473/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [48, 60, 65, 68, 13, 72, 18], ⟨126, true, (116029/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [48, 32, 15, 69, 22, 13], ⟨36, true, (240743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [49, 33, 16, 70, 55, 54], ⟨16, false, (127243/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [50, 34, 17, 71, 22, 16], ⟨236, true, (29283/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 60, 29, 68, 16, 4], ⟨17, true, (7219/50000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (7219/50000)⟩, ⟨236, true, (29283/125000)⟩, ⟨16, false, (127243/200000)⟩, ⟨36, true, (240743/1000000)⟩, ⟨126, true, (116029/250000)⟩, ⟨16, true, (104473/250000)⟩, ⟨579, true, (14737/100000)⟩, ⟨479, true, (209481/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 61, 30, 69, 18, 4], ⟨127, true, (157997/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [12, 62, 31, 70, 75, 67, 66], ⟨457, true, (30151/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 63, 32, 71, 73, 11], ⟨157, true, (30661/200000)⟩⟩, ⟨.polynomial 0, [16, 64], ⟨134, true, (178187/250000)⟩⟩, ⟨.polynomial 43, [7, 54, 77], ⟨34, true, (441967/1000000)⟩⟩, ⟨.polynomial 44, [85, 5, 2], ⟨15, true, (78137/200000)⟩⟩, ⟨.polynomial 45, [7, 82, 79], ⟨234, true, (52533/125000)⟩⟩, ⟨.polynomial 46, [22, 82, 14], ⟨249, true, (284563/500000)⟩⟩]
def state39 : List Endpoint := [⟨249, true, (284563/500000)⟩, ⟨234, true, (52533/125000)⟩, ⟨15, true, (78137/200000)⟩, ⟨34, true, (441967/1000000)⟩, ⟨134, true, (178187/250000)⟩, ⟨157, true, (30661/200000)⟩, ⟨457, true, (30151/200000)⟩, ⟨127, true, (157997/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨249, true, (284563/500000)⟩, ⟨234, true, (52533/125000)⟩, ⟨15, true, (78137/200000)⟩, ⟨34, true, (441967/1000000)⟩, ⟨134, true, (178187/250000)⟩, ⟨157, true, (30661/200000)⟩, ⟨457, true, (30151/200000)⟩, ⟨127, true, (157997/1000000)⟩, ⟨17, true, (7219/50000)⟩, ⟨16, false, (127243/200000)⟩, ⟨579, true, (14737/100000)⟩, ⟨156, true, (16827/62500)⟩, ⟨469, true, (155151/1000000)⟩, ⟨136, false, (260029/500000)⟩, ⟨56, true, (141223/500000)⟩, ⟨267, true, (53619/250000)⟩, ⟨145, false, (57453/200000)⟩, ⟨13, true, (24343/62500)⟩, ⟨123, true, (419407/1000000)⟩, ⟨136, true, (376207/1000000)⟩, ⟨369, true, (100787/500000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294029/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 17, 18, 19, 20, 22, 24, 25, 26, 27, 36, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [7, 15, 36], ⟨126, true, (465473/1000000)⟩⟩, ⟨.polynomial 59, [49, 21, 13], ⟨349, true, (17989/40000)⟩⟩, ⟨.polynomial 60, [5, 21, 19, 50, 29], ⟨36, true, (48211/200000)⟩⟩, ⟨.polynomial 47, [4, 22, 21, 51, 30], ⟨236, true, (29331/125000)⟩⟩, ⟨.polynomial 48, [5, 45, 56, 53, 31], ⟨245, true, (55069/200000)⟩⟩, ⟨.polynomial 8, [57, 53, 56, 9, 35], ⟨146, true, (793/4000)⟩⟩, ⟨.polynomial 49, [57, 4, 6, 54, 36], ⟨469, true, (155279/1000000)⟩⟩, ⟨.polynomial 50, [63, 48, 9, 56, 31], ⟨45, true, (56331/200000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (56331/200000)⟩, ⟨469, true, (155279/1000000)⟩, ⟨146, true, (793/4000)⟩, ⟨245, true, (55069/200000)⟩, ⟨236, true, (29331/125000)⟩, ⟨36, true, (48211/200000)⟩, ⟨349, true, (17989/40000)⟩, ⟨126, true, (465473/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 61, [57, 45, 54, 47, 24], ⟨359, true, (280703/1000000)⟩⟩, ⟨.polynomial 63, [27, 45, 8, 53, 22], ⟨127, true, (158239/1000000)⟩⟩, ⟨.polynomial 12, [14, 47, 53, 51, 34], ⟨149, true, (76919/500000)⟩⟩, ⟨.polynomial 13, [15, 47, 55, 5, 24], ⟨147, true, (16291/100000)⟩⟩, ⟨.polynomial 19, [31, 67, 48, 68, 56, 26, 43], ⟨367, true, (95189/500000)⟩⟩, ⟨.polynomial 21, [62, 12, 54, 9, 59, 64, 40], ⟨256, true, (264387/1000000)⟩⟩, ⟨.polynomial 52, [6, 58, 20, 31, 69, 18, 38], ⟨47, true, (26213/125000)⟩⟩, ⟨.polynomial 53, [52, 63, 4, 60, 54, 34, 31], ⟨369, true, (100853/500000)⟩⟩]
def state41 : List Endpoint := [⟨369, true, (100853/500000)⟩, ⟨47, true, (26213/125000)⟩, ⟨256, true, (264387/1000000)⟩, ⟨367, true, (95189/500000)⟩, ⟨147, true, (16291/100000)⟩, ⟨149, true, (76919/500000)⟩, ⟨127, true, (158239/1000000)⟩, ⟨359, true, (280703/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [74, 52, 71, 15, 37, 27, 25], ⟨257, true, (69563/500000)⟩⟩, ⟨.polynomial 30, [14, 42, 65], ⟨34, true, (442279/1000000)⟩⟩, ⟨.polynomial 54, [3, 26, 6], ⟨14, true, (258497/500000)⟩⟩, ⟨.polynomial 33, [15, 70, 67], ⟨234, true, (52581/125000)⟩⟩, ⟨.polynomial 56, [3, 10, 25], ⟨125, true, (45067/100000)⟩⟩, ⟨.polynomial 35, [4, 71, 31], ⟨259, true, (47437/125000)⟩⟩, ⟨.polynomial 65, [12, 37, 58], ⟨126, true, (93143/200000)⟩⟩, ⟨.polynomial 57, [71, 7, 16], ⟨349, true, (89997/200000)⟩⟩]
def state42 : List Endpoint := [⟨349, true, (89997/200000)⟩, ⟨126, true, (93143/200000)⟩, ⟨259, true, (47437/125000)⟩, ⟨125, true, (45067/100000)⟩, ⟨234, true, (52581/125000)⟩, ⟨14, true, (258497/500000)⟩, ⟨34, true, (442279/1000000)⟩, ⟨257, true, (69563/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [68, 11, 60], ⟨136, true, (188189/500000)⟩⟩, ⟨.polynomial 38, [5], ⟨123, true, (52581/125000)⟩⟩, ⟨.polynomial 39, [28], ⟨13, true, (78137/200000)⟩⟩, ⟨.polynomial 40, [31], ⟨145, false, (71813/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [59, 33, 36, 83, 87, 23, 80], ⟨247, true, (266867/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [60, 34, 37, 84, 51, 15, 6], ⟨267, true, (26927/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 35, 38, 85, 55, 70, 24], ⟨467, true, (14113/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 79, 82, 27, 89, 87, 23], ⟨56, true, (282823/1000000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (282823/1000000)⟩, ⟨467, true, (14113/125000)⟩, ⟨267, true, (26927/125000)⟩, ⟨247, true, (266867/1000000)⟩, ⟨145, false, (71813/250000)⟩, ⟨13, true, (78137/200000)⟩, ⟨123, true, (52581/125000)⟩, ⟨136, true, (188189/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [62, 80, 83, 28, 6, 59], ⟨136, false, (519869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [63, 81, 84, 29, 33, 9], ⟨469, true, (77659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [64, 82, 85, 30, 13, 80, 75], ⟨156, true, (134759/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [65, 83, 86, 31, 13, 26, 74], ⟨569, true, (16527/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [59, 72, 6, 26, 36, 25, 2], ⟨479, true, (209623/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [60, 73, 7, 27, 15, 74, 1], ⟨579, true, (147671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [66, 78, 83, 86, 11, 19, 40], ⟨16, true, (262/625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [66, 33, 14, 87, 21, 12], ⟨36, true, (241417/1000000)⟩⟩]
def state44 : List Endpoint := [⟨36, true, (241417/1000000)⟩, ⟨16, true, (262/625)⟩, ⟨579, true, (147671/1000000)⟩, ⟨479, true, (209623/1000000)⟩, ⟨569, true, (16527/100000)⟩, ⟨156, true, (134759/500000)⟩, ⟨469, true, (77659/500000)⟩, ⟨136, false, (519869/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨36, true, (241417/1000000)⟩, ⟨16, true, (262/625)⟩, ⟨579, true, (147671/1000000)⟩, ⟨479, true, (209623/1000000)⟩, ⟨156, true, (134759/500000)⟩, ⟨469, true, (77659/500000)⟩, ⟨136, false, (519869/1000000)⟩, ⟨56, true, (282823/1000000)⟩, ⟨467, true, (14113/125000)⟩, ⟨267, true, (26927/125000)⟩, ⟨247, true, (266867/1000000)⟩, ⟨145, false, (71813/250000)⟩, ⟨13, true, (78137/200000)⟩, ⟨123, true, (52581/125000)⟩, ⟨136, true, (188189/500000)⟩, ⟨126, true, (93143/200000)⟩, ⟨234, true, (52581/125000)⟩, ⟨369, true, (100853/500000)⟩, ⟨367, true, (95189/500000)⟩, ⟨146, true, (793/4000)⟩, ⟨134, true, (178187/250000)⟩, ⟨16, false, (127243/200000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 24, 27, 34, 44, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [28, 19, 14, 49, 16, 13], ⟨236, true, (235043/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 38, 19, 46, 13, 2], ⟨17, true, (144881/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 39, 20, 47, 15, 17], ⟨127, true, (79281/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [9, 40, 21, 48, 53, 45, 44], ⟨457, true, (75399/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 41, 22, 49, 24, 23], ⟨147, true, (162969/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 42, 23, 50, 52, 9], ⟨157, true, (38353/250000)⟩⟩, ⟨.polynomial 0, [14, 43], ⟨134, true, (356377/500000)⟩⟩, ⟨.polynomial 43, [7, 33, 56], ⟨34, true, (442641/1000000)⟩⟩]
def state45 : List Endpoint := [⟨34, true, (442641/1000000)⟩, ⟨134, true, (356377/500000)⟩, ⟨157, true, (38353/250000)⟩, ⟨147, true, (162969/1000000)⟩, ⟨457, true, (75399/500000)⟩, ⟨127, true, (79281/500000)⟩, ⟨17, true, (144881/1000000)⟩, ⟨236, true, (235043/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [63, 6, 2], ⟨15, true, (391293/1000000)⟩⟩, ⟨.polynomial 45, [8, 61, 58], ⟨234, true, (421043/1000000)⟩⟩, ⟨.polynomial 66, [20, 7, 5], ⟨124, true, (294199/500000)⟩⟩, ⟨.polynomial 46, [21, 62, 14], ⟨249, true, (56949/100000)⟩⟩, ⟨.polynomial 62, [9, 21, 49], ⟨126, true, (233489/500000)⟩⟩, ⟨.polynomial 59, [62, 30, 18], ⟨349, true, (56253/125000)⟩⟩, ⟨.polynomial 60, [6, 28, 26, 63, 42], ⟨36, true, (241579/1000000)⟩⟩, ⟨.polynomial 47, [5, 29, 28, 64, 43], ⟨236, true, (11761/50000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (11761/50000)⟩, ⟨36, true, (241579/1000000)⟩, ⟨349, true, (56253/125000)⟩, ⟨126, true, (233489/500000)⟩, ⟨249, true, (56949/100000)⟩, ⟨124, true, (294199/500000)⟩, ⟨234, true, (421043/1000000)⟩, ⟨15, true, (391293/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 48, [6, 58, 5, 66, 44], ⟨245, true, (275607/1000000)⟩⟩, ⟨.polynomial 8, [6, 66, 69, 10, 48], ⟨146, true, (198303/1000000)⟩⟩, ⟨.polynomial 49, [70, 4, 6, 67, 49], ⟨469, true, (7769/50000)⟩⟩, ⟨.polynomial 50, [75, 61, 10, 69, 44], ⟨45, true, (28189/100000)⟩⟩, ⟨.polynomial 61, [70, 58, 67, 60, 31], ⟨359, true, (70179/250000)⟩⟩, ⟨.polynomial 63, [34, 58, 8, 66, 27], ⟨127, true, (39697/250000)⟩⟩, ⟨.polynomial 12, [15, 60, 66, 64, 47], ⟨149, true, (153839/1000000)⟩⟩, ⟨.polynomial 13, [16, 60, 68, 5, 29], ⟨147, true, (8149/50000)⟩⟩]
def state47 : List Endpoint := [⟨147, true, (8149/50000)⟩, ⟨149, true, (153839/1000000)⟩, ⟨127, true, (39697/250000)⟩, ⟨359, true, (70179/250000)⟩, ⟨45, true, (28189/100000)⟩, ⟨469, true, (7769/50000)⟩, ⟨146, true, (198303/1000000)⟩, ⟨245, true, (275607/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 19, [38, 79, 61, 80, 69, 31, 56], ⟨367, true, (95231/500000)⟩⟩, ⟨.polynomial 21, [75, 12, 67, 9, 72, 77, 53], ⟨256, true, (66249/250000)⟩⟩, ⟨.polynomial 52, [6, 71, 22, 38, 81, 19, 51], ⟨47, true, (26251/125000)⟩⟩, ⟨.polynomial 53, [65, 76, 4, 73, 67, 41, 38], ⟨369, true, (201771/1000000)⟩⟩, ⟨.polynomial 64, [86, 65, 83, 15, 50, 32, 49], ⟨257, true, (139393/1000000)⟩⟩, ⟨.polynomial 30, [14, 55, 78], ⟨34, true, (442803/1000000)⟩⟩, ⟨.polynomial 54, [3, 28, 6], ⟨14, true, (517869/1000000)⟩⟩, ⟨.polynomial 33, [15, 83, 80], ⟨234, true, (21061/50000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (21061/50000)⟩, ⟨14, true, (517869/1000000)⟩, ⟨34, true, (442803/1000000)⟩, ⟨257, true, (139393/1000000)⟩, ⟨369, true, (201771/1000000)⟩, ⟨47, true, (26251/125000)⟩, ⟨256, true, (66249/250000)⟩, ⟨367, true, (95231/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 67, [42, 10, 8], ⟨124, true, (117727/200000)⟩⟩, ⟨.polynomial 56, [4, 11, 27], ⟨125, true, (451593/1000000)⟩⟩, ⟨.polynomial 35, [5, 85, 36], ⟨259, true, (11877/31250)⟩⟩, ⟨.polynomial 65, [13, 44, 72], ⟨126, true, (116801/250000)⟩⟩, ⟨.polynomial 57, [85, 8, 17], ⟨349, true, (450151/1000000)⟩⟩, ⟨.polynomial 37, [82, 12, 74], ⟨136, true, (188231/500000)⟩⟩, ⟨.polynomial 38, [6], ⟨123, true, (21061/50000)⟩⟩, ⟨.polynomial 39, [30], ⟨13, true, (391293/1000000)⟩⟩]
def state49 : List Endpoint := [⟨13, true, (391293/1000000)⟩, ⟨123, true, (21061/50000)⟩, ⟨136, true, (188231/500000)⟩, ⟨349, true, (450151/1000000)⟩, ⟨126, true, (116801/250000)⟩, ⟨259, true, (11877/31250)⟩, ⟨125, true, (451593/1000000)⟩, ⟨124, true, (117727/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨13, true, (391293/1000000)⟩, ⟨123, true, (21061/50000)⟩, ⟨136, true, (188231/500000)⟩, ⟨349, true, (450151/1000000)⟩, ⟨126, true, (116801/250000)⟩, ⟨259, true, (11877/31250)⟩, ⟨125, true, (451593/1000000)⟩, ⟨124, true, (117727/200000)⟩, ⟨234, true, (21061/50000)⟩, ⟨14, true, (517869/1000000)⟩, ⟨34, true, (442803/1000000)⟩, ⟨369, true, (201771/1000000)⟩, ⟨256, true, (66249/250000)⟩, ⟨367, true, (95231/500000)⟩, ⟨149, true, (153839/1000000)⟩, ⟨127, true, (39697/250000)⟩, ⟨359, true, (70179/250000)⟩, ⟨45, true, (28189/100000)⟩, ⟨146, true, (198303/1000000)⟩, ⟨245, true, (275607/1000000)⟩, ⟨236, true, (11761/50000)⟩, ⟨249, true, (56949/100000)⟩, ⟨15, true, (391293/1000000)⟩, ⟨134, true, (356377/500000)⟩, ⟨157, true, (38353/250000)⟩, ⟨17, true, (144881/1000000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨13, false, (321831696261/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 20, 22, 23, 24, 28, 31, 33, 34, 38, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 40, [23], ⟨145, false, (143623/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [37, 25, 26, 60, 64, 20, 8], ⟨247, true, (133547/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [38, 26, 27, 61, 29, 14, 6], ⟨267, true, (26987/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 27, 28, 62, 33, 48, 21], ⟨467, true, (22583/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [39, 57, 60, 24, 66, 64, 21], ⟨56, true, (141503/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [40, 58, 61, 25, 6, 37], ⟨136, false, (259891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [41, 59, 62, 26, 13, 29], ⟨146, true, (198339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [42, 60, 63, 27, 28, 10], ⟨469, true, (155399/1000000)⟩⟩]
def state50 : List Endpoint := [⟨469, true, (155399/1000000)⟩, ⟨146, true, (198339/1000000)⟩, ⟨136, false, (259891/500000)⟩, ⟨56, true, (141503/500000)⟩, ⟨467, true, (22583/200000)⟩, ⟨267, true, (26987/125000)⟩, ⟨247, true, (133547/500000)⟩, ⟨145, false, (143623/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [43, 61, 64, 28, 14, 59, 54], ⟨156, true, (269659/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [44, 62, 65, 29, 14, 25, 53], ⟨569, true, (165359/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [38, 51, 7, 25, 31, 24, 2], ⟨479, true, (52423/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [39, 52, 8, 26, 16, 53, 1], ⟨579, true, (9239/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [45, 57, 62, 65, 12, 21, 34], ⟨16, true, (104967/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [45, 6, 15, 66, 23, 13], ⟨36, true, (60441/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [46, 7, 16, 67, 52, 51], ⟨16, false, (127241/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [47, 8, 17, 68, 23, 16], ⟨236, true, (58851/250000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (58851/250000)⟩, ⟨16, false, (127241/200000)⟩, ⟨36, true, (60441/250000)⟩, ⟨16, true, (104967/250000)⟩, ⟨579, true, (9239/62500)⟩, ⟨479, true, (52423/250000)⟩, ⟨569, true, (165359/1000000)⟩, ⟨156, true, (269659/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [10, 57, 29, 65, 16, 3], ⟨17, true, (145133/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [11, 58, 30, 66, 18, 21], ⟨127, true, (158957/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [12, 59, 31, 67, 72, 64, 63], ⟨457, true, (150819/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 60, 32, 68, 42, 12], ⟨147, true, (163013/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 61, 33, 69, 71, 11], ⟨157, true, (153463/1000000)⟩⟩, ⟨.polynomial 0, [17, 62], ⟨134, true, (142553/200000)⟩⟩, ⟨.polynomial 43, [8, 52, 75], ⟨34, true, (110747/250000)⟩⟩, ⟨.polynomial 44, [82, 6, 2], ⟨15, true, (97899/250000)⟩⟩]
def state52 : List Endpoint := [⟨15, true, (97899/250000)⟩, ⟨34, true, (110747/250000)⟩, ⟨134, true, (142553/200000)⟩, ⟨157, true, (153463/1000000)⟩, ⟨147, true, (163013/1000000)⟩, ⟨457, true, (150819/1000000)⟩, ⟨127, true, (158957/1000000)⟩, ⟨17, true, (145133/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 45, [8, 80, 77], ⟨234, true, (105351/250000)⟩⟩, ⟨.polynomial 66, [23, 7, 5], ⟨124, true, (73633/125000)⟩⟩, ⟨.polynomial 46, [24, 81, 15], ⟨249, true, (284893/500000)⟩⟩, ⟨.polynomial 62, [9, 24, 68], ⟨126, true, (467853/1000000)⟩⟩, ⟨.polynomial 59, [81, 39, 20], ⟨349, true, (45017/100000)⟩⟩, ⟨.polynomial 60, [6, 31, 29, 82, 61], ⟨36, true, (120923/500000)⟩⟩, ⟨.polynomial 47, [5, 32, 31, 83, 62], ⟨236, true, (235487/1000000)⟩⟩, ⟨.polynomial 48, [6, 77, 5, 85, 63], ⟨245, true, (275897/1000000)⟩⟩]
def state53 : List Endpoint := [⟨245, true, (275897/1000000)⟩, ⟨236, true, (235487/1000000)⟩, ⟨36, true, (120923/500000)⟩, ⟨349, true, (45017/100000)⟩, ⟨126, true, (467853/1000000)⟩, ⟨249, true, (284893/500000)⟩, ⟨124, true, (73633/125000)⟩, ⟨234, true, (105351/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨245, true, (275897/1000000)⟩, ⟨236, true, (235487/1000000)⟩, ⟨36, true, (120923/500000)⟩, ⟨349, true, (45017/100000)⟩, ⟨126, true, (467853/1000000)⟩, ⟨249, true, (284893/500000)⟩, ⟨124, true, (73633/125000)⟩, ⟨15, true, (97899/250000)⟩, ⟨134, true, (142553/200000)⟩, ⟨157, true, (153463/1000000)⟩, ⟨457, true, (150819/1000000)⟩, ⟨17, true, (145133/1000000)⟩, ⟨16, false, (127241/200000)⟩, ⟨579, true, (9239/62500)⟩, ⟨156, true, (269659/1000000)⟩, ⟨136, false, (259891/500000)⟩, ⟨56, true, (141503/500000)⟩, ⟨267, true, (26987/125000)⟩, ⟨247, true, (133547/500000)⟩, ⟨145, false, (143623/500000)⟩, ⟨13, true, (391293/1000000)⟩, ⟨123, true, (21061/50000)⟩, ⟨136, true, (188231/500000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨26, true, (33439/250000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨14, false, (741341/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (146665661/800000000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 15, 17, 20, 23, 26, 27, 29, 30, 31, 32, 33, 34, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 8, [6, 49, 52, 8, 32], ⟨146, true, (99203/500000)⟩⟩, ⟨.polynomial 49, [53, 4, 6, 50, 33], ⟨469, true, (155447/1000000)⟩⟩, ⟨.polynomial 50, [58, 44, 9, 52, 28], ⟨45, true, (282007/1000000)⟩⟩, ⟨.polynomial 61, [53, 41, 50, 43, 22], ⟨359, true, (140361/500000)⟩⟩, ⟨.polynomial 63, [25, 41, 8, 49, 19], ⟨127, true, (159073/1000000)⟩⟩, ⟨.polynomial 12, [13, 43, 49, 47, 31], ⟨149, true, (1923/12500)⟩⟩, ⟨.polynomial 13, [14, 43, 51, 5, 21], ⟨147, true, (163027/1000000)⟩⟩, ⟨.polynomial 19, [29, 62, 44, 63, 52, 23, 40], ⟨367, true, (190503/1000000)⟩⟩]
def state54 : List Endpoint := [⟨367, true, (190503/1000000)⟩, ⟨147, true, (163027/1000000)⟩, ⟨149, true, (1923/12500)⟩, ⟨127, true, (159073/1000000)⟩, ⟨359, true, (140361/500000)⟩, ⟨45, true, (282007/1000000)⟩, ⟨469, true, (155447/1000000)⟩, ⟨146, true, (99203/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 21, [58, 12, 50, 9, 55, 60, 37], ⟨256, true, (132669/500000)⟩⟩, ⟨.polynomial 52, [6, 54, 19, 29, 64, 17, 35], ⟨47, true, (210163/1000000)⟩⟩, ⟨.polynomial 53, [48, 59, 4, 56, 50, 32, 29], ⟨369, true, (100901/500000)⟩⟩, ⟨.polynomial 64, [69, 48, 66, 15, 34, 25, 23], ⟨257, true, (69773/500000)⟩⟩, ⟨.polynomial 30, [14, 39, 61], ⟨34, true, (44307/100000)⟩⟩, ⟨.polynomial 54, [3, 24, 6], ⟨14, true, (518323/1000000)⟩⟩, ⟨.polynomial 33, [15, 66, 63], ⟨234, true, (421487/1000000)⟩⟩, ⟨.polynomial 67, [33, 10, 8], ⟨124, true, (294597/500000)⟩⟩]
def state55 : List Endpoint := [⟨124, true, (294597/500000)⟩, ⟨234, true, (421487/1000000)⟩, ⟨14, true, (518323/1000000)⟩, ⟨34, true, (44307/100000)⟩, ⟨257, true, (69773/500000)⟩, ⟨369, true, (100901/500000)⟩, ⟨47, true, (210163/1000000)⟩, ⟨256, true, (132669/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 56, [4, 11, 25], ⟨125, true, (226041/500000)⟩⟩, ⟨.polynomial 35, [5, 68, 30], ⟨259, true, (38037/100000)⟩⟩, ⟨.polynomial 65, [13, 35, 55], ⟨126, true, (467969/1000000)⟩⟩, ⟨.polynomial 57, [68, 8, 17], ⟨349, true, (450249/1000000)⟩⟩, ⟨.polynomial 37, [65, 12, 57], ⟨136, true, (376503/1000000)⟩⟩, ⟨.polynomial 38, [6], ⟨123, true, (421487/1000000)⟩⟩, ⟨.polynomial 39, [29], ⟨13, true, (97899/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [57, 16, 34, 13, 83, 8, 1], ⟨237, true, (250431/1000000)⟩⟩]
def state56 : List Endpoint := [⟨237, true, (250431/1000000)⟩, ⟨13, true, (97899/250000)⟩, ⟨123, true, (421487/1000000)⟩, ⟨136, true, (376503/1000000)⟩, ⟨349, true, (450249/1000000)⟩, ⟨126, true, (467969/1000000)⟩, ⟨259, true, (38037/100000)⟩, ⟨125, true, (226041/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [57, 33, 35, 79, 83, 24, 8], ⟨247, true, (133643/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [58, 34, 36, 80, 49, 16, 6], ⟨267, true, (54037/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [59, 35, 37, 81, 53, 67, 25], ⟨467, true, (28233/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 76, 79, 28, 85, 83, 24], ⟨56, true, (141547/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 77, 80, 29, 6, 57], ⟨136, false, (519741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [61, 78, 81, 30, 13, 37], ⟨146, true, (99213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [62, 79, 82, 31, 35, 10], ⟨469, true, (155459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [63, 80, 83, 32, 14, 78, 73], ⟨156, true, (269733/1000000)⟩⟩]
def state57 : List Endpoint := [⟨156, true, (269733/1000000)⟩, ⟨469, true, (155459/1000000)⟩, ⟨146, true, (99213/500000)⟩, ⟨136, false, (519741/1000000)⟩, ⟨56, true, (141547/500000)⟩, ⟨467, true, (28233/250000)⟩, ⟨267, true, (54037/250000)⟩, ⟨247, true, (133643/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨156, true, (269733/1000000)⟩, ⟨469, true, (155459/1000000)⟩, ⟨146, true, (99213/500000)⟩, ⟨136, false, (519741/1000000)⟩, ⟨56, true, (141547/500000)⟩, ⟨467, true, (28233/250000)⟩, ⟨267, true, (54037/250000)⟩, ⟨247, true, (133643/500000)⟩, ⟨237, true, (250431/1000000)⟩, ⟨13, true, (97899/250000)⟩, ⟨123, true, (421487/1000000)⟩, ⟨136, true, (376503/1000000)⟩, ⟨126, true, (467969/1000000)⟩, ⟨259, true, (38037/100000)⟩, ⟨234, true, (421487/1000000)⟩, ⟨14, true, (518323/1000000)⟩, ⟨34, true, (44307/100000)⟩, ⟨47, true, (210163/1000000)⟩, ⟨367, true, (190503/1000000)⟩, ⟨149, true, (1923/12500)⟩, ⟨127, true, (159073/1000000)⟩, ⟨359, true, (140361/500000)⟩, ⟨236, true, (235487/1000000)⟩, ⟨249, true, (284893/500000)⟩, ⟨15, true, (97899/250000)⟩, ⟨134, true, (142553/200000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨126, false, (348263/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨346, false, (112971/500000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨345, false, (205971/500000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (79985661753/500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (294029/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 22, 24, 26, 27, 28, 33, 37, 39, 40, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [34, 50, 53, 22, 13, 21, 41], ⟨569, true, (82703/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [28, 39, 7, 21, 24, 20, 2], ⟨479, true, (104873/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [29, 40, 8, 22, 15, 41, 1], ⟨579, true, (29581/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [35, 45, 50, 53, 12, 18, 27], ⟨16, true, (84041/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [35, 6, 15, 54, 20, 13], ⟨36, true, (120969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [36, 7, 16, 55, 19, 15], ⟨236, true, (117787/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [9, 44, 24, 52, 15, 2], ⟨17, true, (145259/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [10, 45, 25, 53, 17, 19], ⟨127, true, (31831/200000)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (31831/200000)⟩, ⟨17, true, (145259/1000000)⟩, ⟨236, true, (117787/500000)⟩, ⟨36, true, (120969/500000)⟩, ⟨16, true, (84041/200000)⟩, ⟨579, true, (29581/200000)⟩, ⟨479, true, (104873/500000)⟩, ⟨569, true, (82703/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [11, 46, 26, 54, 39, 38], ⟨347, false, (579837/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [12, 47, 27, 55, 60, 52, 51], ⟨457, true, (150829/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 48, 28, 56, 35, 12], ⟨147, true, (40761/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 49, 29, 57, 59, 11], ⟨157, true, (153489/1000000)⟩⟩, ⟨.polynomial 0, [17, 50], ⟨134, true, (356391/500000)⟩⟩, ⟨.polynomial 43, [8, 42, 63], ⟨34, true, (221581/500000)⟩⟩, ⟨.polynomial 68, [31, 7, 3], ⟨14, true, (259233/500000)⟩⟩, ⟨.polynomial 44, [71, 8, 3], ⟨15, true, (97937/250000)⟩⟩]
def state59 : List Endpoint := [⟨15, true, (97937/250000)⟩, ⟨14, true, (259233/500000)⟩, ⟨34, true, (221581/500000)⟩, ⟨134, true, (356391/500000)⟩, ⟨157, true, (153489/1000000)⟩, ⟨147, true, (40761/250000)⟩, ⟨457, true, (150829/1000000)⟩, ⟨347, false, (579837/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 45, [10, 69, 66], ⟨234, true, (210787/500000)⟩⟩, ⟨.polynomial 66, [24, 9, 6], ⟨124, true, (117897/200000)⟩⟩, ⟨.polynomial 62, [10, 24, 56], ⟨126, true, (468303/1000000)⟩⟩, ⟨.polynomial 47, [2, 30, 29, 69, 50], ⟨236, true, (235613/1000000)⟩⟩, ⟨.polynomial 8, [2, 70, 73, 7, 54], ⟨146, true, (198473/1000000)⟩⟩, ⟨.polynomial 50, [78, 64, 5, 72, 49], ⟨45, true, (141033/500000)⟩⟩, ⟨.polynomial 63, [32, 60, 3, 68, 25], ⟨127, true, (79607/500000)⟩⟩, ⟨.polynomial 12, [10, 62, 68, 66, 51], ⟨149, true, (76921/500000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (76921/500000)⟩, ⟨127, true, (79607/500000)⟩, ⟨45, true, (141033/500000)⟩, ⟨146, true, (198473/1000000)⟩, ⟨236, true, (235613/1000000)⟩, ⟨126, true, (468303/1000000)⟩, ⟨124, true, (117897/200000)⟩, ⟨234, true, (210787/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨149, true, (76921/500000)⟩, ⟨127, true, (79607/500000)⟩, ⟨45, true, (141033/500000)⟩, ⟨146, true, (198473/1000000)⟩, ⟨236, true, (235613/1000000)⟩, ⟨234, true, (210787/500000)⟩, ⟨15, true, (97937/250000)⟩, ⟨14, true, (259233/500000)⟩, ⟨34, true, (221581/500000)⟩, ⟨134, true, (356391/500000)⟩, ⟨457, true, (150829/1000000)⟩, ⟨347, false, (579837/1000000)⟩, ⟨17, true, (145259/1000000)⟩, ⟨579, true, (29581/200000)⟩, ⟨479, true, (104873/500000)⟩, ⟨136, false, (519741/1000000)⟩, ⟨56, true, (141547/500000)⟩, ⟨247, true, (133643/500000)⟩, ⟨237, true, (250431/1000000)⟩, ⟨13, true, (97899/250000)⟩, ⟨123, true, (421487/1000000)⟩, ⟨136, true, (376503/1000000)⟩, ⟨47, true, (210163/1000000)⟩, ⟨27, true, (104651/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (1691/15625)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨124, false, (107603279283/125000000000)⟩, ⟨234, false, (305105978073/500000000000)⟩, ⟨15, false, (609018303569/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (294029/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (22899877373/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14, 15, 17, 21, 22, 27, 28, 31, 32, 33, 34, 35, 41, 50, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 13, [9, 32, 36, 3, 15], ⟨147, true, (32611/200000)⟩⟩, ⟨.polynomial 19, [22, 46, 33, 47, 37, 17, 30], ⟨367, true, (95261/500000)⟩⟩, ⟨.polynomial 69, [7, 14, 11, 25, 22, 24, 29], ⟨37, true, (260693/1000000)⟩⟩, ⟨.polynomial 52, [5, 39, 13, 22, 48, 12, 27], ⟨47, true, (105121/500000)⟩⟩, ⟨.polynomial 28, [12, 34, 0, 39, 1, 38, 15], ⟨68, true, (146611/1000000)⟩⟩, ⟨.polynomial 70, [10, 35, 22, 40, 23, 39, 16], ⟨268, true, (37663/250000)⟩⟩, ⟨.polynomial 71, [54, 37, 13, 47, 53, 20, 33], ⟨79, true, (3077/31250)⟩⟩, ⟨.polynomial 54, [3, 19, 6], ⟨14, true, (129639/250000)⟩⟩]
def state61 : List Endpoint := [⟨14, true, (129639/250000)⟩, ⟨79, true, (3077/31250)⟩, ⟨268, true, (37663/250000)⟩, ⟨68, true, (146611/1000000)⟩, ⟨47, true, (105121/500000)⟩, ⟨37, true, (260693/1000000)⟩, ⟨367, true, (95261/500000)⟩, ⟨147, true, (32611/200000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 72, [33, 3, 42], ⟨48, true, (69567/200000)⟩⟩, ⟨.polynomial 32, [54, 2, 22], ⟨59, true, (339369/1000000)⟩⟩, ⟨.polynomial 33, [14, 52, 49], ⟨234, true, (421613/1000000)⟩⟩, ⟨.polynomial 67, [28, 12, 10], ⟨124, true, (117911/200000)⟩⟩, ⟨.polynomial 73, [54, 6, 46], ⟨248, true, (84163/250000)⟩⟩, ⟨.polynomial 37, [49, 11, 45], ⟨136, true, (188261/500000)⟩⟩, ⟨.polynomial 38, [3], ⟨123, true, (421613/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [43, 54, 57, 19, 3, 24], ⟨146, true, (49621/250000)⟩⟩]
def state62 : List Endpoint := [⟨146, true, (49621/250000)⟩, ⟨123, true, (421613/1000000)⟩, ⟨136, true, (188261/500000)⟩, ⟨248, true, (84163/250000)⟩, ⟨124, true, (117911/200000)⟩, ⟨234, true, (421613/1000000)⟩, ⟨59, true, (339369/1000000)⟩, ⟨48, true, (69567/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨146, true, (49621/250000)⟩, ⟨123, true, (421613/1000000)⟩, ⟨136, true, (188261/500000)⟩, ⟨248, true, (84163/250000)⟩, ⟨234, true, (421613/1000000)⟩, ⟨59, true, (339369/1000000)⟩, ⟨48, true, (69567/200000)⟩, ⟨14, true, (129639/250000)⟩, ⟨149, true, (76921/500000)⟩, ⟨15, true, (97937/250000)⟩, ⟨134, true, (356391/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (420014338247/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 5, 6, 7, 8, 16, 22, 25, 40, 42, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [12, 0, 2, 18, 4, 1], ⟨236, true, (117827/500000)⟩⟩]
def state63 : List Endpoint := [⟨236, true, (117827/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-129639/250000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-339369/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-421613/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-84163/250000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-356391/500000),[])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-76921/500000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-117827/500000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor28 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-69567/200000),[])]
def factor29 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-97937/250000),[])]
def factor30 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-188261/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨14, true, (129639/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((129639/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (339369/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((339369/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨234, true, (421613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((421613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (84163/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((84163/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (356391/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((356391/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (76921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((76921/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (117827/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((117827/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨48, true, (69567/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((69567/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (97937/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((97937/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (188261/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((188261/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((35577/250000),(150353/500000)), ((132337/1000000),(217783/1000000)), ((699019/1000000),(96431/125000)), ((130869/200000),(91483/125000)), ((130869/200000),(91483/125000)), ((168093/250000),(845057/1000000)), ((766663/1000000),(20301/25000)), ((373907/1000000),(9503/20000)), ((44929/200000),(316483/1000000)), ((66207/125000),(640131/1000000)), ((457559/500000),1), ((35577/250000),(69741/200000)), ((132337/1000000),(305037/1000000)), ((427903/500000),1)]

def box0 : Box := [((62601/500000),(34791/100000)), ((125461/1000000),(14201/40000)), ((294029/500000),(434121/500000)), ((294029/500000),(821509/1000000)), ((294029/500000),(821509/1000000)), ((321879/500000),(433233/500000)), ((168219/250000),(429819/500000)), ((252261/1000000),(591361/1000000)), ((218061/1000000),(214093/500000)), ((93931/200000),(347071/500000)), ((754857/1000000),1), ((25041/200000),(457841/1000000)), ((125461/1000000),(43357/100000)), ((760573/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62601/500000)⟩, ⟨1,1,true,(125461/1000000)⟩, ⟨2,0,false,(34791/100000)⟩, ⟨2,5,true,(321879/500000)⟩, ⟨3,12,false,(43357/100000)⟩, ⟨4,12,true,(125461/1000000)⟩, ⟨5,11,true,(25041/200000)⟩, ⟨6,1,false,(14201/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62601/500000),(34791/100000)), ((125461/1000000),(14201/40000)), ((319339/500000),(433219/500000)), ((625837/1000000),(821509/1000000)), ((294029/500000),(191639/250000)), ((321879/500000),(433233/500000)), ((168219/250000),(429819/500000)), ((252261/1000000),(591361/1000000)), ((218061/1000000),(214093/500000)), ((93931/200000),(347071/500000)), ((100869/125000),1), ((25041/200000),(218281/500000)), ((125461/1000000),(43357/100000)), ((789829/1000000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(319339/500000)⟩, ⟨7,11,false,(218281/500000)⟩, ⟨8,2,false,(433219/500000)⟩, ⟨8,10,true,(100869/125000)⟩, ⟨9,4,false,(194667/250000)⟩, ⟨10,3,true,(625837/1000000)⟩, ⟨11,4,false,(191639/250000)⟩, ⟨12,13,true,(789829/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62601/500000),(34791/100000)), ((125461/1000000),(14201/40000)), ((319339/500000),(433219/500000)), ((625837/1000000),(821509/1000000)), ((294029/500000),(191639/250000)), ((321879/500000),(106867/125000)), ((168219/250000),(26543/31250)), ((318031/1000000),(573677/1000000)), ((218061/1000000),(377893/1000000)), ((30961/62500),(677777/1000000)), ((100869/125000),1), ((25041/200000),(218281/500000)), ((125461/1000000),(43357/100000)), ((164677/200000),1)]
def cutGroup2 : List Cut := [⟨13,5,false,(106867/125000)⟩, ⟨13,13,true,(164677/200000)⟩, ⟨14,7,true,(318031/1000000)⟩, ⟨15,6,false,(26543/31250)⟩, ⟨16,9,false,(677777/1000000)⟩, ⟨17,8,false,(377893/1000000)⟩, ⟨17,9,true,(30961/62500)⟩, ⟨18,7,false,(573677/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125509/1000000),(34791/100000)), ((127497/1000000),(14201/40000)), ((319339/500000),(43319/50000)), ((625837/1000000),(191639/250000)), ((294029/500000),(191639/250000)), ((321879/500000),(106867/125000)), ((351319/500000),(26543/31250)), ((318031/1000000),(573677/1000000)), ((218461/1000000),(377893/1000000)), ((30961/62500),(677777/1000000)), ((100869/125000),1), ((125509/1000000),(218281/500000)), ((127497/1000000),(43357/100000)), ((164677/200000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(218461/1000000)⟩, ⟨20,6,true,(351319/500000)⟩, ⟨21,0,true,(125509/1000000)⟩, ⟨22,11,true,(125509/1000000)⟩, ⟨23,2,false,(43319/50000)⟩, ⟨24,12,true,(127497/1000000)⟩, ⟨25,1,true,(127497/1000000)⟩, ⟨26,3,false,(191639/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((67681/500000),(16819/50000)), ((129243/1000000),(14201/40000)), ((319339/500000),(40727/50000)), ((625837/1000000),(191639/250000)), ((625837/1000000),(191639/250000)), ((326959/500000),(106867/125000)), ((351319/500000),(26543/31250)), ((318031/1000000),(573677/1000000)), ((218461/1000000),(377893/1000000)), ((30961/62500),(677777/1000000)), ((100869/125000),1), ((125509/1000000),(418721/1000000)), ((127497/1000000),(187029/500000)), ((164677/200000),1)]
def cutGroup4 : List Cut := [⟨26,4,true,(625837/1000000)⟩, ⟨27,2,false,(40727/50000)⟩, ⟨0,0,true,(67681/500000)⟩, ⟨1,1,true,(129243/1000000)⟩, ⟨28,11,false,(418721/1000000)⟩, ⟨2,0,false,(16819/50000)⟩, ⟨2,5,true,(326959/500000)⟩, ⟨3,12,false,(187029/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((67681/500000),(16819/50000)), ((129243/1000000),(264531/1000000)), ((169813/250000),(40727/50000)), ((129131/200000),(191639/250000)), ((625837/1000000),(18649/25000)), ((326959/500000),(106867/125000)), ((351319/500000),(26543/31250)), ((318031/1000000),(573677/1000000)), ((218461/1000000),(377893/1000000)), ((30961/62500),(677777/1000000)), ((857357/1000000),1), ((135707/1000000),(379937/1000000)), ((129243/1000000),(187029/500000)), ((164677/200000),1)]
def cutGroup5 : List Cut := [⟨4,12,true,(129243/1000000)⟩, ⟨5,11,true,(135707/1000000)⟩, ⟨6,1,false,(264531/1000000)⟩, ⟨6,2,true,(169813/250000)⟩, ⟨7,11,false,(379937/1000000)⟩, ⟨8,10,true,(857357/1000000)⟩, ⟨9,4,false,(18649/25000)⟩, ⟨10,3,true,(129131/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((67681/500000),(16819/50000)), ((129243/1000000),(264531/1000000)), ((169813/250000),(40727/50000)), ((129131/200000),(191639/250000)), ((625837/1000000),(148619/200000)), ((326959/500000),(424249/500000)), ((351319/500000),(417643/500000)), ((343871/1000000),(573677/1000000)), ((218461/1000000),(347871/1000000)), ((514707/1000000),(665283/1000000)), ((857357/1000000),1), ((135707/1000000),(379937/1000000)), ((129243/1000000),(187029/500000)), ((419631/500000),1)]
def cutGroup6 : List Cut := [⟨11,4,false,(148619/200000)⟩, ⟨13,5,false,(424249/500000)⟩, ⟨13,13,true,(419631/500000)⟩, ⟨14,7,true,(343871/1000000)⟩, ⟨15,6,false,(417643/500000)⟩, ⟨16,9,false,(665283/1000000)⟩, ⟨17,8,false,(347871/1000000)⟩, ⟨17,9,true,(514707/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((135707/1000000),(16819/50000)), ((130473/1000000),(264531/1000000)), ((169813/250000),(40727/50000)), ((129131/200000),(148619/200000)), ((625837/1000000),(148619/200000)), ((326959/500000),(424249/500000)), ((186189/250000),(417643/500000)), ((343871/1000000),(2059/4000)), ((222243/1000000),(347871/1000000)), ((514707/1000000),(665283/1000000)), ((857357/1000000),1), ((135707/1000000),(379937/1000000)), ((130473/1000000),(9333/25000)), ((419631/500000),1)]
def cutGroup7 : List Cut := [⟨18,7,false,(2059/4000)⟩, ⟨19,8,true,(222243/1000000)⟩, ⟨19,12,false,(9333/25000)⟩, ⟨20,6,true,(186189/250000)⟩, ⟨21,0,true,(135707/1000000)⟩, ⟨24,12,true,(130473/1000000)⟩, ⟨25,1,true,(130473/1000000)⟩, ⟨26,3,false,(148619/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((142053/1000000),(164971/500000)), ((26329/200000),(264531/1000000)), ((169813/250000),(785157/1000000)), ((129131/200000),(148619/200000)), ((129131/200000),(148619/200000)), ((660609/1000000),(424249/500000)), ((186189/250000),(417643/500000)), ((343871/1000000),(2059/4000)), ((222243/1000000),(347871/1000000)), ((514707/1000000),(665283/1000000)), ((438411/500000),1), ((135707/1000000),(379937/1000000)), ((130473/1000000),(21721/62500)), ((419631/500000),1)]
def cutGroup8 : List Cut := [⟨26,4,true,(129131/200000)⟩, ⟨27,2,false,(785157/1000000)⟩, ⟨27,10,true,(438411/500000)⟩, ⟨0,0,true,(142053/1000000)⟩, ⟨1,1,true,(26329/200000)⟩, ⟨2,0,false,(164971/500000)⟩, ⟨2,5,true,(660609/1000000)⟩, ⟨3,12,false,(21721/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((142053/1000000),(160657/500000)), ((26329/200000),(217783/1000000)), ((699019/1000000),(785157/1000000)), ((129131/200000),(148619/200000)), ((129131/200000),(148619/200000)), ((669237/1000000),(424249/500000)), ((186189/250000),(417643/500000)), ((343871/1000000),(2059/4000)), ((222243/1000000),(347871/1000000)), ((514707/1000000),(665283/1000000)), ((881811/1000000),1), ((35577/250000),(177703/500000)), ((26329/200000),(21721/62500)), ((419631/500000),1)]
def cutGroup9 : List Cut := [⟨29,0,false,(160657/500000)⟩, ⟨29,5,true,(669237/1000000)⟩, ⟨4,12,true,(26329/200000)⟩, ⟨5,11,true,(35577/250000)⟩, ⟨6,1,false,(217783/1000000)⟩, ⟨6,2,true,(699019/1000000)⟩, ⟨7,11,false,(177703/500000)⟩, ⟨8,10,true,(881811/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((142053/1000000),(160657/500000)), ((26329/200000),(217783/1000000)), ((699019/1000000),(785157/1000000)), ((130869/200000),(148619/200000)), ((129131/200000),(91483/125000)), ((669237/1000000),(845057/1000000)), ((186189/250000),(417643/500000)), ((373907/1000000),(2059/4000)), ((222243/1000000),(347871/1000000)), ((514707/1000000),(665283/1000000)), ((892333/1000000),1), ((35577/250000),(177703/500000)), ((26329/200000),(21721/62500)), ((427903/500000),1)]
def cutGroup10 : List Cut := [⟨9,4,false,(91633/125000)⟩, ⟨10,3,true,(130869/200000)⟩, ⟨11,4,false,(91483/125000)⟩, ⟨13,5,false,(845057/1000000)⟩, ⟨13,13,true,(427903/500000)⟩, ⟨14,7,true,(90149/250000)⟩, ⟨30,10,true,(892333/1000000)⟩, ⟨31,7,true,(373907/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((142053/1000000),(150353/500000)), ((26329/200000),(217783/1000000)), ((699019/1000000),(785157/1000000)), ((130869/200000),(148619/200000)), ((129131/200000),(91483/125000)), ((168093/250000),(845057/1000000)), ((186189/250000),(20301/25000)), ((373907/1000000),(9503/20000)), ((44929/200000),(316483/1000000)), ((66207/125000),(640131/1000000)), ((892333/1000000),1), ((35577/250000),(177703/500000)), ((26329/200000),(21721/62500)), ((427903/500000),1)]
def cutGroup11 : List Cut := [⟨15,6,false,(20301/25000)⟩, ⟨16,5,true,(168093/250000)⟩, ⟨16,9,false,(640131/1000000)⟩, ⟨17,0,false,(150353/500000)⟩, ⟨17,8,false,(316483/1000000)⟩, ⟨17,9,true,(66207/125000)⟩, ⟨18,7,false,(9503/20000)⟩, ⟨19,8,true,(44929/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((35577/250000),(150353/500000)), ((132337/1000000),(217783/1000000)), ((699019/1000000),(96431/125000)), ((130869/200000),(91483/125000)), ((130869/200000),(91483/125000)), ((168093/250000),(845057/1000000)), ((766663/1000000),(20301/25000)), ((373907/1000000),(9503/20000)), ((44929/200000),(316483/1000000)), ((66207/125000),(640131/1000000)), ((892333/1000000),1), ((35577/250000),(177703/500000)), ((132337/1000000),(305037/1000000)), ((427903/500000),1)]
def cutGroup12 : List Cut := [⟨19,12,false,(305037/1000000)⟩, ⟨20,6,true,(766663/1000000)⟩, ⟨21,0,true,(35577/250000)⟩, ⟨24,12,true,(132337/1000000)⟩, ⟨25,1,true,(132337/1000000)⟩, ⟨26,3,false,(91483/125000)⟩, ⟨26,4,true,(130869/200000)⟩, ⟨27,2,false,(96431/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨27,10,true,(457559/500000)⟩, ⟨27,11,false,(69741/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCQS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  exact coordinate_bounds p hbox hs hstate63


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (7,8,9) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-54198875917/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-11379624971/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-46247911343/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-46545344609/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-40599135723/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-6092288257/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-1442791707/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-450482131541/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3748871541/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2675902533/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-21413802959/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-16746524163/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-176969393853/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-169609337777/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-32480100869/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-147580222419/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-161296911/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-313891950027/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) false) := by
    apply Bracket.fact_intro (1,6,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((2831727707/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-37438489467/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (7,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((299582024113/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (1,8,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨136, false, (427648065047/1000000000000)⟩, ⟨358, false, (31655904717/100000000000)⟩, ⟨345, false, (20854768271/62500000000)⟩, ⟨234, false, (58467791613/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (108873318521/500000000000)⟩, ⟨456, true, (88295269/781250000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (176969393853/500000000000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨267, true, (6095507007/25000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (50747452877/125000000000)⟩, ⟨235, true, (120309/250000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,6) false (427648065047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((427648065047/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (31655904717/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31655904717/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (20854768271/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((20854768271/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (58467791613/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((58467791613/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,7) false (108873318521/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 7 true
              [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8])] ((-108873318521/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (88295269/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-88295269/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,7) true (176969393853/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
              [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-176969393853/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,7) true (6095507007/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 7 false
              [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7])] ((-6095507007/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (50747452877/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-50747452877/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (120309/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-120309/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,6,8⟩
def clause : Clause := [[(1,[345, 368]), (-1,[346, 358]), (-1,[348, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,4,6⟩
def clause : Clause := [[(-1,[235, 456]), (-1,[245, 356]), (1,[256, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(-1,[356, 578]), (-1,[357, 568]), (1,[358, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,2,3,7,8⟩
def clause : Clause := [[(-1,[236, 678]), (-1,[267, 368]), (1,[268, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(-1,[246, 567]), (1,[256, 467]), (-1,[267, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (1,[256, 468]), (-1,[268, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(-1,[346, 568]), (-1,[356, 468]), (1,[368, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [[(-1,[346, 678]), (1,[367, 468]), (-1,[368, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 16, 14], ⟨236, false, (281743/1000000)⟩⟩, ⟨.polynomial 1, [15, 13, 9], ⟨345, true, (299017/1000000)⟩⟩, ⟨.polynomial 1, [4, 16, 14], ⟨456, false, (147677/1000000)⟩⟩, ⟨.polynomial 2, [4, 15, 9], ⟨368, false, (408/3125)⟩⟩, ⟨.polynomial 3, [4, 13, 9], ⟨367, false, (241649/1000000)⟩⟩, ⟨.polynomial 4, [12, 11, 9], ⟨578, true, (201873/500000)⟩⟩, ⟨.polynomial 5, [20, 16, 19, 18, 8], ⟨368, true, (103681/1000000)⟩⟩, ⟨.polynomial 6, [24, 21, 23, 5, 10], ⟨456, true, (35043/250000)⟩⟩]
def state0 : List Endpoint := [⟨456, true, (35043/250000)⟩, ⟨368, true, (103681/1000000)⟩, ⟨578, true, (201873/500000)⟩, ⟨367, false, (241649/1000000)⟩, ⟨368, false, (408/3125)⟩, ⟨456, false, (147677/1000000)⟩, ⟨345, true, (299017/1000000)⟩, ⟨236, false, (281743/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [26, 0, 25, 20, 10], ⟨256, true, (315311/1000000)⟩⟩, ⟨.polynomial 8, [21, 3, 20, 15, 10], ⟨567, true, (44519/200000)⟩⟩, ⟨.polynomial 9, [26, 22, 1, 24, 7], ⟨236, true, (128567/500000)⟩⟩, ⟨.polynomial 9, [10, 8, 27, 23, 25], ⟨256, false, (354387/1000000)⟩⟩, ⟨.polynomial 10, [1, 16, 27, 5, 7], ⟨268, true, (50893/250000)⟩⟩, ⟨.polynomial 11, [29, 3, 28, 5, 1], ⟨467, true, (154853/1000000)⟩⟩, ⟨.polynomial 12, [30, 20, 1, 6, 2], ⟨468, true, (4197/40000)⟩⟩, ⟨.polynomial 13, [29, 21, 27, 0, 12], ⟨368, true, (124643/1000000)⟩⟩]
def state1 : List Endpoint := [⟨368, true, (124643/1000000)⟩, ⟨468, true, (4197/40000)⟩, ⟨467, true, (154853/1000000)⟩, ⟨268, true, (50893/250000)⟩, ⟨256, false, (354387/1000000)⟩, ⟨236, true, (128567/500000)⟩, ⟨567, true, (44519/200000)⟩, ⟨256, true, (315311/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [12, 13, 30, 22, 28], ⟨468, false, (1429/12500)⟩⟩, ⟨.polynomial 14, [31, 21, 1, 3, 0], ⟨367, true, (61123/250000)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (61123/250000)⟩, ⟨468, false, (1429/12500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 0) (u := 13) (low := (61123/250000)) (high := (241649/1000000))
    hstate2 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmpm.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCQS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCQS
  exact Stage2.excluded p hc hbox hAFP hAFQ hAEP hAQS hBEP hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmpmpmm
