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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmpmpp

/-! The scalar contradiction of the RE/HA route BoundsRmpmppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmmm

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

def facts : List SFact := [Bracket.fact (6,9,4) false, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((20161984271183/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((11206661/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((102562933/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((52603043349/690250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1115521500959/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-4321/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-6676057500959/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht7 (by rfl)
  let tb18 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41163409677781/62750000000000)⟩, ⟨39, false, (5238177113/6300100000)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21586590322219/62750000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (279/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26007627453/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (43907157/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((43907157/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (232313/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((232313/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (297768468181/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((297768468181/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26007627453/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41163409677781/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41163409677781/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (5238177113/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((5238177113/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (135664239/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((135664239/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (14249163/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((14249163/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21586590322219/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21586590322219/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21586590322219/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21586590322219/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(-1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.2
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 47, 30], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [6, 38, 33], ⟨346, false, (139313/500000)⟩⟩, ⟨.polynomial 2, [71, 58, 67, 65, 17], ⟨25, true, (210857/1000000)⟩⟩, ⟨.polynomial 3, [66, 56, 65, 60, 13], ⟨37, true, (57377/500000)⟩⟩, ⟨.polynomial 4, [73, 52, 71, 56, 25], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [74, 41, 68, 55, 21], ⟨235, true, (2703/25000)⟩⟩, ⟨.polynomial 6, [70, 43, 69, 46, 11], ⟨36, true, (88009/500000)⟩⟩, ⟨.polynomial 7, [2, 46, 57, 48, 8], ⟨234, true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (21567/200000)⟩, ⟨36, true, (88009/500000)⟩, ⟨235, true, (2703/25000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (57377/500000)⟩, ⟨25, true, (210857/1000000)⟩, ⟨346, false, (139313/500000)⟩, ⟨126, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [3, 47, 58, 49, 17], ⟨138, true, (112739/1000000)⟩⟩, ⟨.polynomial 8, [69, 56, 68, 57, 30], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [7, 41, 66, 59, 24], ⟨259, true, (29711/200000)⟩⟩, ⟨.polynomial 10, [74, 43, 72, 48, 16], ⟨56, true, (70961/500000)⟩⟩, ⟨.polynomial 11, [75, 39, 69, 50, 23], ⟨357, true, (943/6250)⟩⟩, ⟨.polynomial 12, [61, 37, 57, 3, 12], ⟨147, true, (22227/200000)⟩⟩, ⟨.polynomial 13, [49, 71, 38, 77, 48, 2, 25], ⟨367, true, (4211/31250)⟩⟩, ⟨.polynomial 14, [64, 70, 48, 81, 63, 72, 22], ⟨47, true, (24299/200000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (24299/200000)⟩, ⟨367, true, (4211/31250)⟩, ⟨147, true, (22227/200000)⟩, ⟨357, true, (943/6250)⟩, ⟨56, true, (70961/500000)⟩, ⟨259, true, (29711/200000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨138, true, (112739/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [84, 53, 63, 79, 75, 10, 21], ⟨26, true, (184647/1000000)⟩⟩, ⟨.polynomial 16, [64, 4, 46, 11, 63, 54, 22], ⟨267, true, (53843/500000)⟩⟩, ⟨.polynomial 17, [12, 8, 55, 66, 69, 51, 22], ⟨256, true, (51459/500000)⟩⟩, ⟨.polynomial 18, [88, 44, 13, 72, 82, 62, 39], ⟨379, true, (49633/500000)⟩⟩, ⟨.polynomial 19, [3, 79, 67], ⟨24, true, (370647/1000000)⟩⟩, ⟨.polynomial 20, [14, 80, 61], ⟨34, true, (181009/500000)⟩⟩, ⟨.polynomial 21, [18, 75, 2], ⟨39, true, (15351/50000)⟩⟩, ⟨.polynomial 22, [7, 78, 9], ⟨14, true, (32563/100000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (32563/100000)⟩, ⟨39, true, (15351/50000)⟩, ⟨34, true, (181009/500000)⟩, ⟨24, true, (370647/1000000)⟩, ⟨379, true, (49633/500000)⟩, ⟨256, true, (51459/500000)⟩, ⟨267, true, (53843/500000)⟩, ⟨26, true, (184647/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [71, 5, 56], ⟨245, true, (144459/500000)⟩⟩, ⟨.polynomial 24, [69, 7, 49], ⟨126, true, (146843/500000)⟩⟩, ⟨.polynomial 25, [60, 11, 50], ⟨136, true, (20047/62500)⟩⟩, ⟨.polynomial 26, [61, 7, 50], ⟨139, true, (142633/500000)⟩⟩, ⟨.polynomial 27, [20], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 28, [87], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 29, [71], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 30, [73], ⟨135, false, (721/1000)⟩⟩]
def state3 : List Endpoint := [⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨139, true, (142633/500000)⟩, ⟨136, true, (20047/62500)⟩, ⟨126, true, (146843/500000)⟩, ⟨245, true, (144459/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [53, 79, 91, 15, 51, 45], ⟨16, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [54, 80, 92, 16, 100, 41], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 81, 93, 17, 4, 5, 38], ⟨136, false, (147021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [56, 82, 94, 18, 11, 83], ⟨146, true, (34357/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [57, 83, 95, 19, 92, 25, 67], ⟨569, true, (125557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [55, 80, 90, 103, 98, 12, 68], ⟨457, true, (13831/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 78, 97, 31, 96, 76, 71], ⟨156, true, (1171/6250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [52, 25, 94, 23, 108, 31, 10], ⟨237, true, (3889/40000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (3889/40000)⟩, ⟨156, true, (1171/6250)⟩, ⟨457, true, (13831/100000)⟩, ⟨569, true, (125557/1000000)⟩, ⟨146, true, (34357/250000)⟩, ⟨136, false, (147021/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨237, true, (3889/40000)⟩, ⟨156, true, (1171/6250)⟩, ⟨457, true, (13831/100000)⟩, ⟨569, true, (125557/1000000)⟩, ⟨146, true, (34357/250000)⟩, ⟨136, false, (147021/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (142633/500000)⟩, ⟨136, true, (20047/62500)⟩, ⟨126, true, (146843/500000)⟩, ⟨245, true, (144459/500000)⟩, ⟨39, true, (15351/50000)⟩, ⟨34, true, (181009/500000)⟩, ⟨24, true, (370647/1000000)⟩, ⟨256, true, (51459/500000)⟩, ⟨26, true, (184647/1000000)⟩, ⟨47, true, (24299/200000)⟩, ⟨147, true, (22227/200000)⟩, ⟨138, true, (112739/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨36, true, (88009/500000)⟩, ⟨235, true, (2703/25000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21586590322219/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 26, 31, 32, 33, 34, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 56, 57, 58, 61, 62, 63, 64, 66, 67, 68, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 93, 94, 95, 96, 97, 99, 103, 107, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [39, 21, 68, 20, 69, 50, 47], ⟨579, true, (30113/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [38, 49, 69, 71, 18, 15, 65], ⟨247, true, (71503/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [39, 50, 70, 72, 21, 20, 15], ⟨267, true, (28263/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [40, 51, 71, 73, 19, 62, 61], ⟨347, true, (43647/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [41, 52, 72, 74, 28, 58, 16], ⟨367, true, (136791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 53, 73, 75, 76, 56, 9], ⟨467, true, (4963/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [42, 5, 72, 76, 78, 21], ⟨37, true, (59351/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [14, 53, 74, 75, 76, 54, 10], ⟨579, true, (126407/1000000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (126407/1000000)⟩, ⟨37, true, (59351/500000)⟩, ⟨467, true, (4963/50000)⟩, ⟨367, true, (136791/1000000)⟩, ⟨347, true, (43647/125000)⟩, ⟨267, true, (28263/200000)⟩, ⟨247, true, (71503/200000)⟩, ⟨579, true, (30113/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [42, 12, 21, 71, 73, 64, 30], ⟨368, true, (47547/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [15, 55, 6, 70, 73, 13], ⟨147, true, (61593/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [43, 55, 70, 71, 28, 11, 13], ⟨567, true, (3791/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [43, 62, 65, 68, 4, 31, 81], ⟨67, true, (12981/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [43, 16, 24, 69, 86, 29, 85], ⟨26, true, (48651/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 3, 66, 9, 87, 30, 86], ⟨27, true, (122459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [45, 4, 67, 10, 44, 41], ⟨478, false, (154109/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [20, 61, 10, 68, 23, 69], ⟨357, false, (95651/200000)⟩⟩]
def state6 : List Endpoint := [⟨357, false, (95651/200000)⟩, ⟨478, false, (154109/250000)⟩, ⟨27, true, (122459/1000000)⟩, ⟨26, true, (48651/250000)⟩, ⟨67, true, (12981/125000)⟩, ⟨567, true, (3791/31250)⟩, ⟨147, true, (61593/500000)⟩, ⟨368, true, (47547/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 62, 11, 69, 74, 20], ⟨147, true, (65741/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [22, 63, 12, 70, 72, 18], ⟨157, true, (114293/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [3, 62, 67, 12, 41, 18, 83], ⟨236, true, (767/8000)⟩⟩, ⟨.polynomial 31, [83, 52], ⟨249, true, (12589/31250)⟩⟩, ⟨.polynomial 32, [14, 66], ⟨124, true, (69911/100000)⟩⟩, ⟨.polynomial 33, [15, 67], ⟨134, true, (69911/100000)⟩⟩, ⟨.polynomial 34, [9, 93, 85], ⟨24, true, (95151/250000)⟩⟩, ⟨.polynomial 35, [9, 89, 83], ⟨29, true, (308459/1000000)⟩⟩]
def state7 : List Endpoint := [⟨29, true, (308459/1000000)⟩, ⟨24, true, (95151/250000)⟩, ⟨134, true, (69911/100000)⟩, ⟨124, true, (69911/100000)⟩, ⟨249, true, (12589/31250)⟩, ⟨236, true, (767/8000)⟩, ⟨157, true, (114293/1000000)⟩, ⟨147, true, (65741/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [44, 92, 7], ⟨14, true, (345977/1000000)⟩⟩, ⟨.polynomial 37, [95, 93, 7], ⟨15, true, (300293/1000000)⟩⟩, ⟨.polynomial 38, [96, 92, 18], ⟨59, true, (312407/1000000)⟩⟩, ⟨.polynomial 39, [95, 15, 73], ⟨16, true, (36231/125000)⟩⟩, ⟨.polynomial 40, [81, 23, 74], ⟨136, true, (322791/1000000)⟩⟩, ⟨.polynomial 41, [103, 9, 5, 52, 72], ⟨239, true, (102503/1000000)⟩⟩, ⟨.polynomial 42, [104, 8, 40, 53, 71], ⟨123, true, (115091/1000000)⟩⟩, ⟨.polynomial 7, [0, 87, 96, 9, 59], ⟨234, true, (5487/50000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (5487/50000)⟩, ⟨123, true, (115091/1000000)⟩, ⟨239, true, (102503/1000000)⟩, ⟨136, true, (322791/1000000)⟩, ⟨16, true, (36231/125000)⟩, ⟨59, true, (312407/1000000)⟩, ⟨15, true, (300293/1000000)⟩, ⟨14, true, (345977/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨234, true, (5487/50000)⟩, ⟨123, true, (115091/1000000)⟩, ⟨239, true, (102503/1000000)⟩, ⟨136, true, (322791/1000000)⟩, ⟨16, true, (36231/125000)⟩, ⟨59, true, (312407/1000000)⟩, ⟨15, true, (300293/1000000)⟩, ⟨14, true, (345977/1000000)⟩, ⟨24, true, (95151/250000)⟩, ⟨134, true, (69911/100000)⟩, ⟨124, true, (69911/100000)⟩, ⟨236, true, (767/8000)⟩, ⟨157, true, (114293/1000000)⟩, ⟨357, false, (95651/200000)⟩, ⟨27, true, (122459/1000000)⟩, ⟨567, true, (3791/31250)⟩, ⟨368, true, (47547/500000)⟩, ⟨579, true, (126407/1000000)⟩, ⟨247, true, (71503/200000)⟩, ⟨237, true, (3889/40000)⟩, ⟨156, true, (1171/6250)⟩, ⟨457, true, (13831/100000)⟩, ⟨136, false, (147021/250000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (142633/500000)⟩, ⟨245, true, (144459/500000)⟩, ⟨235, true, (2703/25000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21586590322219/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 18, 21, 23, 24, 30, 32, 33, 34, 37, 39, 40, 41, 42, 43, 46, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 100, 102, 103, 104, 105, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 7, [1, 58, 65, 9, 39], ⟨138, true, (11473/100000)⟩⟩, ⟨.polynomial 43, [58, 17, 57, 0, 23], ⟨358, true, (52357/500000)⟩⟩, ⟨.polynomial 8, [9, 66, 71, 12, 48], ⟨146, true, (140859/1000000)⟩⟩, ⟨.polynomial 44, [73, 24, 71, 63, 16], ⟨45, true, (104541/500000)⟩⟩, ⟨.polynomial 45, [74, 24, 10, 60, 28], ⟨56, true, (177857/1000000)⟩⟩, ⟨.polynomial 46, [33, 55, 68, 57, 30], ⟨259, true, (4809/25000)⟩⟩, ⟨.polynomial 47, [15, 56, 33, 60, 30], ⟨149, true, (69521/500000)⟩⟩, ⟨.polynomial 48, [16, 56, 62, 4, 29], ⟨147, true, (132833/1000000)⟩⟩]
def state9 : List Endpoint := [⟨147, true, (132833/1000000)⟩, ⟨149, true, (69521/500000)⟩, ⟨259, true, (4809/25000)⟩, ⟨56, true, (177857/1000000)⟩, ⟨45, true, (104541/500000)⟩, ⟨146, true, (140859/1000000)⟩, ⟨358, true, (52357/500000)⟩, ⟨138, true, (11473/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [11, 76, 57, 78, 63, 3, 48], ⟨367, true, (145987/1000000)⟩⟩, ⟨.polynomial 49, [35, 73, 12, 17, 13, 9, 47], ⟨36, true, (10303/50000)⟩⟩, ⟨.polynomial 50, [36, 28, 65, 18, 77, 10, 48], ⟨37, true, (165829/1000000)⟩⟩, ⟨.polynomial 51, [7, 72, 63, 25, 16, 29, 52], ⟨257, true, (10789/62500)⟩⟩, ⟨.polynomial 15, [20, 68, 76, 82, 81, 41, 48], ⟨26, true, (25623/125000)⟩⟩, ⟨.polynomial 52, [9, 68, 34, 39, 81, 22, 37], ⟨47, true, (85333/500000)⟩⟩, ⟨.polynomial 53, [9, 69, 29, 40, 82, 17, 38], ⟨67, true, (697/6250)⟩⟩, ⟨.polynomial 54, [65, 74, 8, 71, 67, 18, 40], ⟨369, true, (1349/8000)⟩⟩]
def state10 : List Endpoint := [⟨369, true, (1349/8000)⟩, ⟨67, true, (697/6250)⟩, ⟨47, true, (85333/500000)⟩, ⟨26, true, (25623/125000)⟩, ⟨257, true, (10789/62500)⟩, ⟨37, true, (165829/1000000)⟩, ⟨36, true, (10303/50000)⟩, ⟨367, true, (145987/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [35, 9, 77, 25, 18, 8, 54], ⟨379, true, (6571/62500)⟩⟩, ⟨.polynomial 56, [17, 37, 27, 73, 18, 70, 52], ⟨256, true, (13731/125000)⟩⟩, ⟨.polynomial 57, [78, 66, 72, 1, 27, 35, 42], ⟨479, true, (88283/500000)⟩⟩, ⟨.polynomial 19, [6, 88, 83], ⟨24, true, (48873/125000)⟩⟩, ⟨.polynomial 20, [10, 89, 79], ⟨34, true, (19603/50000)⟩⟩, ⟨.polynomial 22, [7, 88, 13], ⟨14, true, (396499/1000000)⟩⟩, ⟨.polynomial 23, [86, 4, 75], ⟨245, true, (36981/125000)⟩⟩, ⟨.polynomial 25, [78, 14, 72], ⟨136, true, (331987/1000000)⟩⟩]
def state11 : List Endpoint := [⟨136, true, (331987/1000000)⟩, ⟨245, true, (36981/125000)⟩, ⟨14, true, (396499/1000000)⟩, ⟨34, true, (19603/50000)⟩, ⟨24, true, (48873/125000)⟩, ⟨479, true, (88283/500000)⟩, ⟨256, true, (13731/125000)⟩, ⟨379, true, (6571/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [79, 7, 72], ⟨139, true, (4549/15625)⟩⟩, ⟨.polynomial 28, [31], ⟨13, true, (300293/1000000)⟩⟩, ⟨.polynomial 29, [35], ⟨145, false, (30089/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [73, 91, 96, 14, 1, 28, 62], ⟨136, false, (146059/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [74, 92, 97, 15, 6, 38], ⟨146, true, (147669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [75, 93, 98, 16, 34, 23, 81], ⟨569, true, (33991/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [75, 91, 96, 44, 26, 7, 82], ⟨457, true, (145247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 90, 100, 21, 37, 88, 85], ⟨156, true, (47439/250000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (47439/250000)⟩, ⟨457, true, (145247/1000000)⟩, ⟨569, true, (33991/250000)⟩, ⟨146, true, (147669/1000000)⟩, ⟨136, false, (146059/250000)⟩, ⟨145, false, (30089/100000)⟩, ⟨13, true, (300293/1000000)⟩, ⟨139, true, (4549/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨156, true, (47439/250000)⟩, ⟨457, true, (145247/1000000)⟩, ⟨569, true, (33991/250000)⟩, ⟨146, true, (147669/1000000)⟩, ⟨136, false, (146059/250000)⟩, ⟨145, false, (30089/100000)⟩, ⟨13, true, (300293/1000000)⟩, ⟨139, true, (4549/15625)⟩, ⟨136, true, (331987/1000000)⟩, ⟨245, true, (36981/125000)⟩, ⟨14, true, (396499/1000000)⟩, ⟨34, true, (19603/50000)⟩, ⟨24, true, (48873/125000)⟩, ⟨479, true, (88283/500000)⟩, ⟨369, true, (1349/8000)⟩, ⟨67, true, (697/6250)⟩, ⟨47, true, (85333/500000)⟩, ⟨257, true, (10789/62500)⟩, ⟨37, true, (165829/1000000)⟩, ⟨147, true, (132833/1000000)⟩, ⟨149, true, (69521/500000)⟩, ⟨358, true, (52357/500000)⟩, ⟨234, true, (5487/50000)⟩, ⟨123, true, (115091/1000000)⟩, ⟨59, true, (312407/1000000)⟩, ⟨15, true, (300293/1000000)⟩, ⟨134, true, (69911/100000)⟩, ⟨124, true, (69911/100000)⟩, ⟨236, true, (767/8000)⟩, ⟨157, true, (114293/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135664239/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 24, 25, 30, 32, 33, 37, 38, 41, 42, 43, 44, 55, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [44, 19, 67, 16, 72, 22, 23], ⟨237, true, (50037/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [43, 30, 68, 69, 13, 10, 28], ⟨247, true, (369147/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [44, 31, 69, 70, 13, 63, 28], ⟨347, true, (357777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 32, 70, 71, 72, 58, 6], ⟨467, true, (100703/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [34, 55, 19, 71, 28, 56, 6], ⟨579, true, (8319/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [44, 55, 67, 68, 33, 13, 19], ⟨367, true, (14893/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [44, 61, 63, 66, 12, 16, 31], ⟨16, true, (319549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [45, 62, 64, 67, 25, 23, 75], ⟨67, true, (123123/1000000)⟩⟩]
def state13 : List Endpoint := [⟨67, true, (123123/1000000)⟩, ⟨16, true, (319549/1000000)⟩, ⟨367, true, (14893/100000)⟩, ⟨579, true, (8319/62500)⟩, ⟨467, true, (100703/1000000)⟩, ⟨347, true, (357777/1000000)⟩, ⟨247, true, (369147/1000000)⟩, ⟨237, true, (50037/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [46, 63, 65, 68, 7, 6, 25], ⟨267, true, (168453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [46, 12, 17, 69, 81, 21, 80], ⟨26, true, (102933/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [47, 29, 66, 7, 82, 22, 81], ⟨27, true, (124617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [48, 30, 67, 8, 47, 44], ⟨478, false, (611999/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [16, 63, 6, 68, 18, 5], ⟨17, true, (98667/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [17, 64, 7, 69, 44, 70], ⟨357, false, (29791/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 65, 8, 70, 40, 17], ⟨147, true, (16849/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 66, 9, 71, 73, 15], ⟨157, true, (115427/1000000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (115427/1000000)⟩, ⟨147, true, (16849/125000)⟩, ⟨357, false, (29791/62500)⟩, ⟨17, true, (98667/1000000)⟩, ⟨478, false, (611999/1000000)⟩, ⟨27, true, (124617/1000000)⟩, ⟨26, true, (102933/500000)⟩, ⟨267, true, (168453/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [4, 65, 69, 12, 38, 15, 81], ⟨236, true, (48309/500000)⟩⟩, ⟨.polynomial 32, [13, 68], ⟨124, true, (700553/1000000)⟩⟩, ⟨.polynomial 33, [14, 69], ⟨134, true, (700553/1000000)⟩⟩, ⟨.polynomial 34, [9, 88, 83], ⟨24, true, (195933/500000)⟩⟩, ⟨.polynomial 36, [36, 7, 5], ⟨14, true, (3233/8000)⟩⟩, ⟨.polynomial 37, [89, 8, 5], ⟨15, true, (153547/500000)⟩⟩, ⟨.polynomial 38, [90, 88, 17], ⟨59, true, (4986/15625)⟩⟩, ⟨.polynomial 58, [40, 86, 7], ⟨125, true, (381051/1000000)⟩⟩]
def state15 : List Endpoint := [⟨125, true, (381051/1000000)⟩, ⟨59, true, (4986/15625)⟩, ⟨15, true, (153547/500000)⟩, ⟨14, true, (3233/8000)⟩, ⟨24, true, (195933/500000)⟩, ⟨134, true, (700553/1000000)⟩, ⟨124, true, (700553/1000000)⟩, ⟨236, true, (48309/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 59, [87, 15, 75], ⟨126, true, (354453/1000000)⟩⟩, ⟨.polynomial 40, [81, 19, 76], ⟨136, true, (33493/100000)⟩⟩, ⟨.polynomial 42, [98, 7, 32, 48, 72], ⟨123, true, (29681/250000)⟩⟩, ⟨.polynomial 5, [99, 48, 97, 92, 72], ⟨235, true, (13767/125000)⟩⟩, ⟨.polynomial 7, [1, 87, 93, 9, 62], ⟨234, true, (13803/125000)⟩⟩, ⟨.polynomial 8, [8, 93, 98, 11, 77], ⟨146, true, (148891/1000000)⟩⟩, ⟨.polynomial 60, [1, 0, 94, 11, 70], ⟨346, true, (93089/1000000)⟩⟩, ⟨.polynomial 61, [92, 51, 12, 85, 66], ⟨145, true, (125897/1000000)⟩⟩]
def state16 : List Endpoint := [⟨145, true, (125897/1000000)⟩, ⟨346, true, (93089/1000000)⟩, ⟨146, true, (148891/1000000)⟩, ⟨234, true, (13803/125000)⟩, ⟨235, true, (13767/125000)⟩, ⟨123, true, (29681/250000)⟩, ⟨136, true, (33493/100000)⟩, ⟨126, true, (354453/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨145, true, (125897/1000000)⟩, ⟨346, true, (93089/1000000)⟩, ⟨146, true, (148891/1000000)⟩, ⟨234, true, (13803/125000)⟩, ⟨235, true, (13767/125000)⟩, ⟨123, true, (29681/250000)⟩, ⟨136, true, (33493/100000)⟩, ⟨126, true, (354453/1000000)⟩, ⟨125, true, (381051/1000000)⟩, ⟨59, true, (4986/15625)⟩, ⟨15, true, (153547/500000)⟩, ⟨24, true, (195933/500000)⟩, ⟨134, true, (700553/1000000)⟩, ⟨124, true, (700553/1000000)⟩, ⟨236, true, (48309/500000)⟩, ⟨157, true, (115427/1000000)⟩, ⟨357, false, (29791/62500)⟩, ⟨17, true, (98667/1000000)⟩, ⟨27, true, (124617/1000000)⟩, ⟨67, true, (123123/1000000)⟩, ⟨16, true, (319549/1000000)⟩, ⟨579, true, (8319/62500)⟩, ⟨247, true, (369147/1000000)⟩, ⟨156, true, (47439/250000)⟩, ⟨457, true, (145247/1000000)⟩, ⟨136, false, (146059/250000)⟩, ⟨145, false, (30089/100000)⟩, ⟨13, true, (300293/1000000)⟩, ⟨139, true, (4549/15625)⟩, ⟨245, true, (36981/125000)⟩, ⟨479, true, (88283/500000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 24, 25, 27, 30, 32, 33, 36, 37, 38, 39, 41, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [68, 24, 66, 60, 16], ⟨45, true, (8703/40000)⟩⟩, ⟨.polynomial 46, [30, 53, 9, 55, 27], ⟨259, true, (104609/500000)⟩⟩, ⟨.polynomial 47, [14, 54, 30, 2, 34], ⟨149, true, (141199/1000000)⟩⟩, ⟨.polynomial 48, [15, 54, 59, 5, 28], ⟨147, true, (8451/62500)⟩⟩, ⟨.polynomial 49, [31, 67, 10, 15, 24, 7, 45], ⟨36, true, (110931/500000)⟩⟩, ⟨.polynomial 50, [32, 27, 61, 16, 22, 8, 46], ⟨37, true, (180481/1000000)⟩⟩, ⟨.polynomial 51, [5, 67, 60, 24, 15, 28, 50], ⟨257, true, (9061/50000)⟩⟩, ⟨.polynomial 15, [18, 64, 70, 75, 74, 11, 46], ⟨26, true, (103821/500000)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (103821/500000)⟩, ⟨257, true, (9061/50000)⟩, ⟨37, true, (180481/1000000)⟩, ⟨36, true, (110931/500000)⟩, ⟨147, true, (8451/62500)⟩, ⟨149, true, (141199/1000000)⟩, ⟨259, true, (104609/500000)⟩, ⟨45, true, (8703/40000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [7, 64, 32, 35, 74, 20, 40], ⟨47, true, (178921/1000000)⟩⟩, ⟨.polynomial 54, [61, 10, 6, 66, 63, 15, 35], ⟨369, true, (35187/200000)⟩⟩, ⟨.polynomial 56, [13, 33, 23, 67, 15, 65, 48], ⟨256, true, (22167/200000)⟩⟩, ⟨.polynomial 62, [14, 61, 23, 72, 16, 41, 52], ⟨379, true, (27491/250000)⟩⟩, ⟨.polynomial 57, [72, 62, 12, 0, 24, 33, 44], ⟨479, true, (92259/500000)⟩⟩, ⟨.polynomial 19, [5, 80, 76], ⟨24, true, (196821/500000)⟩⟩, ⟨.polynomial 20, [9, 81, 15], ⟨34, true, (407951/1000000)⟩⟩, ⟨.polynomial 22, [6, 32, 11], ⟨14, true, (103201/250000)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (103201/250000)⟩, ⟨34, true, (407951/1000000)⟩, ⟨24, true, (196821/500000)⟩, ⟨479, true, (92259/500000)⟩, ⟨379, true, (27491/250000)⟩, ⟨256, true, (22167/200000)⟩, ⟨369, true, (35187/200000)⟩, ⟨47, true, (178921/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [79, 5, 71], ⟨245, true, (59367/200000)⟩⟩, ⟨.polynomial 63, [18, 74, 72], ⟨345, true, (279089/1000000)⟩⟩, ⟨.polynomial 26, [74, 6, 68], ⟨139, true, (73991/250000)⟩⟩, ⟨.polynomial 28, [29], ⟨13, true, (153547/500000)⟩⟩, ⟨.polynomial 29, [20], ⟨134, false, (874103/1000000)⟩⟩, ⟨.polynomial 29, [33], ⟨145, false, (299447/1000000)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (720911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [71, 86, 90, 15, 3, 28, 2], ⟨136, false, (581083/1000000)⟩⟩]
def state19 : List Endpoint := [⟨136, false, (581083/1000000)⟩, ⟨135, false, (720911/1000000)⟩, ⟨145, false, (299447/1000000)⟩, ⟨134, false, (874103/1000000)⟩, ⟨13, true, (153547/500000)⟩, ⟨139, true, (73991/250000)⟩, ⟨345, true, (279089/1000000)⟩, ⟨245, true, (59367/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [72, 87, 91, 16, 8, 37], ⟨146, true, (150061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [73, 88, 92, 17, 34, 23, 79], ⟨569, true, (139139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [73, 87, 91, 44, 25, 9, 80], ⟨457, true, (367/2500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [73, 28, 94, 22, 37, 85, 27], ⟨156, true, (96197/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [73, 24, 45, 19, 98, 31, 33], ⟨237, true, (20279/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 44, 46, 95, 15, 12, 42], ⟨247, true, (185327/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 45, 47, 96, 15, 12, 42], ⟨347, true, (72203/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 46, 48, 97, 98, 86, 6], ⟨467, true, (1263/12500)⟩⟩]
def state20 : List Endpoint := [⟨467, true, (1263/12500)⟩, ⟨347, true, (72203/200000)⟩, ⟨247, true, (185327/500000)⟩, ⟨237, true, (20279/200000)⟩, ⟨156, true, (96197/500000)⟩, ⟨457, true, (367/2500)⟩, ⟨569, true, (139139/1000000)⟩, ⟨146, true, (150061/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨467, true, (1263/12500)⟩, ⟨347, true, (72203/200000)⟩, ⟨247, true, (185327/500000)⟩, ⟨237, true, (20279/200000)⟩, ⟨156, true, (96197/500000)⟩, ⟨457, true, (367/2500)⟩, ⟨569, true, (139139/1000000)⟩, ⟨146, true, (150061/1000000)⟩, ⟨136, false, (581083/1000000)⟩, ⟨135, false, (720911/1000000)⟩, ⟨145, false, (299447/1000000)⟩, ⟨134, false, (874103/1000000)⟩, ⟨13, true, (153547/500000)⟩, ⟨139, true, (73991/250000)⟩, ⟨245, true, (59367/200000)⟩, ⟨14, true, (103201/250000)⟩, ⟨24, true, (196821/500000)⟩, ⟨479, true, (92259/500000)⟩, ⟨369, true, (35187/200000)⟩, ⟨47, true, (178921/1000000)⟩, ⟨257, true, (9061/50000)⟩, ⟨37, true, (180481/1000000)⟩, ⟨147, true, (8451/62500)⟩, ⟨149, true, (141199/1000000)⟩, ⟨234, true, (13803/125000)⟩, ⟨136, true, (33493/100000)⟩, ⟨126, true, (354453/1000000)⟩, ⟨59, true, (4986/15625)⟩, ⟨15, true, (153547/500000)⟩, ⟨134, true, (700553/1000000)⟩, ⟨236, true, (48309/500000)⟩, ⟨17, true, (98667/1000000)⟩, ⟨67, true, (123123/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 22, 23, 25, 26, 28, 29, 35, 38, 39, 41, 42, 44, 46, 49, 51, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [33, 51, 32, 31, 27, 52, 6], ⟨579, true, (135043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [42, 8, 27, 63, 25, 30], ⟨346, true, (93237/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [42, 52, 62, 63, 32, 27, 20], ⟨367, true, (151179/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [42, 58, 60, 1, 15, 18, 31], ⟨16, true, (328253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [43, 59, 61, 2, 25, 23, 69], ⟨67, true, (31927/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [44, 60, 62, 3, 8, 7, 25], ⟨267, true, (42827/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 13, 31, 4, 75, 22, 74], ⟨26, true, (52049/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [18, 29, 63, 8, 76, 23, 75], ⟨27, true, (62493/500000)⟩⟩]
def state21 : List Endpoint := [⟨27, true, (62493/500000)⟩, ⟨26, true, (52049/250000)⟩, ⟨267, true, (42827/250000)⟩, ⟨67, true, (31927/250000)⟩, ⟨16, true, (328253/1000000)⟩, ⟨367, true, (151179/1000000)⟩, ⟨346, true, (93237/1000000)⟩, ⟨579, true, (135043/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [19, 30, 64, 9, 46, 43], ⟨478, false, (305257/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [17, 60, 6, 65, 21, 5], ⟨17, true, (25421/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [18, 61, 7, 66, 19, 67], ⟨357, false, (475269/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 62, 8, 67, 40, 18], ⟨147, true, (136137/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [20, 63, 9, 68, 70, 16], ⟨157, true, (29119/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [4, 62, 66, 13, 37, 16, 76], ⟨236, true, (96933/1000000)⟩⟩, ⟨.polynomial 32, [14, 65], ⟨124, true, (70089/100000)⟩⟩, ⟨.polynomial 33, [15, 66], ⟨134, true, (70089/100000)⟩⟩]
def state22 : List Endpoint := [⟨134, true, (70089/100000)⟩, ⟨124, true, (70089/100000)⟩, ⟨236, true, (96933/1000000)⟩, ⟨157, true, (29119/250000)⟩, ⟨147, true, (136137/1000000)⟩, ⟨357, false, (475269/1000000)⟩, ⟨17, true, (25421/250000)⟩, ⟨478, false, (305257/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [9, 82, 78], ⟨24, true, (98549/250000)⟩⟩, ⟨.polynomial 36, [36, 7, 5], ⟨14, true, (208371/500000)⟩⟩, ⟨.polynomial 37, [83, 8, 5], ⟨15, true, (7779/25000)⟩⟩, ⟨.polynomial 38, [84, 83, 18], ⟨59, true, (321043/1000000)⟩⟩, ⟨.polynomial 58, [40, 81, 7], ⟨125, true, (48837/125000)⟩⟩, ⟨.polynomial 1, [19, 78, 76], ⟨345, true, (279237/1000000)⟩⟩, ⟨.polynomial 40, [78, 19, 73], ⟨136, true, (337179/1000000)⟩⟩, ⟨.polynomial 42, [92, 7, 35, 47, 69], ⟨123, true, (119919/1000000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (119919/1000000)⟩, ⟨136, true, (337179/1000000)⟩, ⟨345, true, (279237/1000000)⟩, ⟨125, true, (48837/125000)⟩, ⟨59, true, (321043/1000000)⟩, ⟨15, true, (7779/25000)⟩, ⟨14, true, (208371/500000)⟩, ⟨24, true, (98549/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 7, [0, 83, 87, 8, 60], ⟨234, true, (11063/100000)⟩⟩, ⟨.polynomial 8, [7, 87, 91, 10, 73], ⟨146, true, (150637/1000000)⟩⟩, ⟨.polynomial 60, [1, 0, 88, 10, 67], ⟨346, true, (4669/50000)⟩⟩, ⟨.polynomial 61, [5, 50, 11, 81, 64], ⟨145, true, (7919/62500)⟩⟩, ⟨.polynomial 44, [95, 33, 93, 6, 17], ⟨45, true, (44001/200000)⟩⟩, ⟨.polynomial 46, [43, 81, 8, 83, 39], ⟨259, true, (26691/125000)⟩⟩, ⟨.polynomial 64, [6, 18, 15, 86, 41], ⟨127, true, (93247/1000000)⟩⟩, ⟨.polynomial 47, [15, 83, 44, 3, 40], ⟨149, true, (71217/500000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (71217/500000)⟩, ⟨127, true, (93247/1000000)⟩, ⟨259, true, (26691/125000)⟩, ⟨45, true, (44001/200000)⟩, ⟨145, true, (7919/62500)⟩, ⟨346, true, (4669/50000)⟩, ⟨146, true, (150637/1000000)⟩, ⟨234, true, (11063/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨149, true, (71217/500000)⟩, ⟨127, true, (93247/1000000)⟩, ⟨259, true, (26691/125000)⟩, ⟨45, true, (44001/200000)⟩, ⟨145, true, (7919/62500)⟩, ⟨346, true, (4669/50000)⟩, ⟨146, true, (150637/1000000)⟩, ⟨234, true, (11063/100000)⟩, ⟨123, true, (119919/1000000)⟩, ⟨136, true, (337179/1000000)⟩, ⟨345, true, (279237/1000000)⟩, ⟨59, true, (321043/1000000)⟩, ⟨15, true, (7779/25000)⟩, ⟨24, true, (98549/250000)⟩, ⟨134, true, (70089/100000)⟩, ⟨124, true, (70089/100000)⟩, ⟨236, true, (96933/1000000)⟩, ⟨157, true, (29119/250000)⟩, ⟨17, true, (25421/250000)⟩, ⟨27, true, (62493/500000)⟩, ⟨26, true, (52049/250000)⟩, ⟨267, true, (42827/250000)⟩, ⟨67, true, (31927/250000)⟩, ⟨16, true, (328253/1000000)⟩, ⟨579, true, (135043/1000000)⟩, ⟨247, true, (185327/500000)⟩, ⟨156, true, (96197/500000)⟩, ⟨457, true, (367/2500)⟩, ⟨136, false, (581083/1000000)⟩, ⟨135, false, (720911/1000000)⟩, ⟨145, false, (299447/1000000)⟩, ⟨134, false, (874103/1000000)⟩, ⟨13, true, (153547/500000)⟩, ⟨479, true, (92259/500000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 22, 24, 25, 26, 27, 28, 31, 34, 36, 37, 40, 41, 42, 43, 44, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 48, [14, 52, 57, 6, 28], ⟨147, true, (136283/1000000)⟩⟩, ⟨.polynomial 49, [33, 63, 10, 14, 24, 8, 43], ⟨36, true, (225659/1000000)⟩⟩, ⟨.polynomial 50, [34, 27, 59, 15, 20, 9, 44], ⟨37, true, (7381/40000)⟩⟩, ⟨.polynomial 51, [6, 64, 58, 22, 14, 28, 48], ⟨257, true, (45747/250000)⟩⟩, ⟨.polynomial 52, [7, 61, 31, 36, 69, 18, 33], ⟨47, true, (45333/250000)⟩⟩, ⟨.polynomial 54, [58, 10, 5, 63, 60, 14, 35], ⟨369, true, (35591/200000)⟩⟩, ⟨.polynomial 56, [13, 32, 21, 64, 14, 62, 37], ⟨256, true, (111679/1000000)⟩⟩, ⟨.polynomial 62, [14, 58, 21, 68, 15, 40, 49], ⟨379, true, (111351/1000000)⟩⟩]
def state25 : List Endpoint := [⟨379, true, (111351/1000000)⟩, ⟨256, true, (111679/1000000)⟩, ⟨369, true, (35591/200000)⟩, ⟨47, true, (45333/250000)⟩, ⟨257, true, (45747/250000)⟩, ⟨37, true, (7381/40000)⟩, ⟨36, true, (225659/1000000)⟩, ⟨147, true, (136283/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 57, [18, 59, 12, 0, 22, 32, 37], ⟨479, true, (37377/200000)⟩⟩, ⟨.polynomial 20, [7, 75, 14], ⟨34, true, (412039/1000000)⟩⟩, ⟨.polynomial 22, [5, 28, 9], ⟨14, true, (419299/1000000)⟩⟩, ⟨.polynomial 23, [73, 4, 67], ⟨245, true, (297679/1000000)⟩⟩, ⟨.polynomial 24, [13, 33, 64], ⟨126, true, (71511/200000)⟩⟩, ⟨.polynomial 63, [18, 71, 69], ⟨345, true, (13969/50000)⟩⟩, ⟨.polynomial 26, [71, 6, 65], ⟨139, true, (297351/1000000)⟩⟩, ⟨.polynomial 28, [27], ⟨13, true, (7779/25000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (7779/25000)⟩, ⟨139, true, (297351/1000000)⟩, ⟨345, true, (13969/50000)⟩, ⟨126, true, (71511/200000)⟩, ⟨245, true, (297679/1000000)⟩, ⟨14, true, (419299/1000000)⟩, ⟨34, true, (412039/1000000)⟩, ⟨479, true, (37377/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [20], ⟨134, false, (54581/62500)⟩⟩, ⟨.polynomial 29, [31], ⟨145, false, (29911/100000)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (36031/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [68, 81, 85, 39, 3, 27, 2], ⟨136, false, (72473/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [69, 82, 86, 40, 9, 35], ⟨146, true, (150981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [70, 83, 87, 41, 32, 23, 76], ⟨569, true, (139981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [70, 83, 86, 41, 25, 10, 77], ⟨457, true, (18417/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 28, 89, 21, 35, 82, 27], ⟨156, true, (96771/500000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (96771/500000)⟩, ⟨457, true, (18417/125000)⟩, ⟨569, true, (139981/1000000)⟩, ⟨146, true, (150981/1000000)⟩, ⟨136, false, (72473/125000)⟩, ⟨135, false, (36031/50000)⟩, ⟨145, false, (29911/100000)⟩, ⟨134, false, (54581/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [70, 23, 42, 19, 93, 31, 32], ⟨237, true, (101863/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 42, 43, 90, 38, 13, 40], ⟨247, true, (371529/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 43, 44, 91, 16, 12, 40], ⟨347, true, (362187/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [71, 44, 45, 92, 93, 83, 6], ⟨467, true, (10117/100000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [62, 80, 50, 46, 39, 81, 6], ⟨579, true, (33927/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [71, 8, 16, 91, 36, 43], ⟨346, true, (5839/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [71, 81, 91, 31, 46, 39, 24], ⟨367, true, (38039/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [71, 87, 89, 1, 15, 20, 43], ⟨16, true, (66561/200000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (66561/200000)⟩, ⟨367, true, (38039/250000)⟩, ⟨346, true, (5839/62500)⟩, ⟨579, true, (33927/250000)⟩, ⟨467, true, (10117/100000)⟩, ⟨347, true, (362187/1000000)⟩, ⟨247, true, (371529/1000000)⟩, ⟨237, true, (101863/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨16, true, (66561/200000)⟩, ⟨367, true, (38039/250000)⟩, ⟨346, true, (5839/62500)⟩, ⟨579, true, (33927/250000)⟩, ⟨467, true, (10117/100000)⟩, ⟨347, true, (362187/1000000)⟩, ⟨247, true, (371529/1000000)⟩, ⟨237, true, (101863/1000000)⟩, ⟨156, true, (96771/500000)⟩, ⟨457, true, (18417/125000)⟩, ⟨146, true, (150981/1000000)⟩, ⟨136, false, (72473/125000)⟩, ⟨135, false, (36031/50000)⟩, ⟨145, false, (29911/100000)⟩, ⟨134, false, (54581/62500)⟩, ⟨13, true, (7779/25000)⟩, ⟨139, true, (297351/1000000)⟩, ⟨245, true, (297679/1000000)⟩, ⟨479, true, (37377/200000)⟩, ⟨47, true, (45333/250000)⟩, ⟨257, true, (45747/250000)⟩, ⟨37, true, (7381/40000)⟩, ⟨147, true, (136283/1000000)⟩, ⟨149, true, (71217/500000)⟩, ⟨234, true, (11063/100000)⟩, ⟨123, true, (119919/1000000)⟩, ⟨136, true, (337179/1000000)⟩, ⟨24, true, (98549/250000)⟩, ⟨134, true, (70089/100000)⟩, ⟨124, true, (70089/100000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 23, 27, 28, 29, 31, 32, 39, 40, 41, 45, 46, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [36, 52, 54, 2, 21, 19, 61], ⟨67, true, (129/1000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [37, 53, 55, 3, 8, 7, 21], ⟨267, true, (172151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 12, 28, 4, 67, 29, 66], ⟨26, true, (209291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [17, 25, 56, 8, 68, 30, 67], ⟨27, true, (5003/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [18, 26, 57, 9, 29, 33], ⟨127, true, (46677/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [19, 27, 58, 10, 40, 37], ⟨478, false, (60989/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [17, 54, 7, 59, 21, 6], ⟨17, true, (51647/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [18, 55, 8, 60, 19, 61], ⟨357, false, (474521/1000000)⟩⟩]
def state29 : List Endpoint := [⟨357, false, (474521/1000000)⟩, ⟨17, true, (51647/500000)⟩, ⟨478, false, (60989/100000)⟩, ⟨127, true, (46677/500000)⟩, ⟨27, true, (5003/40000)⟩, ⟨26, true, (209291/1000000)⟩, ⟨267, true, (172151/1000000)⟩, ⟨67, true, (129/1000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 56, 9, 61, 36, 18], ⟨147, true, (136643/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [20, 57, 10, 62, 64, 17], ⟨157, true, (116921/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [4, 56, 60, 14, 34, 17, 69], ⟨236, true, (97039/1000000)⟩⟩, ⟨.polynomial 32, [15, 59], ⟨124, true, (35051/50000)⟩⟩, ⟨.polynomial 33, [16, 60], ⟨134, true, (35051/50000)⟩⟩, ⟨.polynomial 34, [10, 75, 71], ⟨24, true, (395291/1000000)⟩⟩, ⟨.polynomial 36, [33, 7, 5], ⟨14, true, (421269/1000000)⟩⟩, ⟨.polynomial 37, [76, 8, 5], ⟨15, true, (62643/200000)⟩⟩]
def state30 : List Endpoint := [⟨15, true, (62643/200000)⟩, ⟨14, true, (421269/1000000)⟩, ⟨24, true, (395291/1000000)⟩, ⟨134, true, (35051/50000)⟩, ⟨124, true, (35051/50000)⟩, ⟨236, true, (97039/1000000)⟩, ⟨157, true, (116921/1000000)⟩, ⟨147, true, (136643/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 38, [77, 76, 19], ⟨59, true, (80427/250000)⟩⟩, ⟨.polynomial 58, [37, 12, 7], ⟨125, true, (393263/1000000)⟩⟩, ⟨.polynomial 1, [20, 72, 70], ⟨345, true, (4366/15625)⟩⟩, ⟨.polynomial 40, [72, 20, 67], ⟨136, true, (84539/250000)⟩⟩, ⟨.polynomial 42, [85, 7, 35, 44, 63], ⟨123, true, (24111/200000)⟩⟩, ⟨.polynomial 7, [0, 77, 80, 8, 54], ⟨234, true, (55367/500000)⟩⟩, ⟨.polynomial 8, [7, 80, 84, 10, 67], ⟨146, true, (30253/200000)⟩⟩, ⟨.polynomial 60, [1, 0, 81, 10, 61], ⟨346, true, (93491/1000000)⟩⟩]
def state31 : List Endpoint := [⟨346, true, (93491/1000000)⟩, ⟨146, true, (30253/200000)⟩, ⟨234, true, (55367/500000)⟩, ⟨123, true, (24111/200000)⟩, ⟨136, true, (84539/250000)⟩, ⟨345, true, (4366/15625)⟩, ⟨125, true, (393263/1000000)⟩, ⟨59, true, (80427/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [5, 47, 11, 75, 58], ⟨145, true, (127169/1000000)⟩⟩, ⟨.polynomial 44, [88, 34, 86, 6, 17], ⟨45, true, (110497/500000)⟩⟩, ⟨.polynomial 46, [43, 75, 8, 77, 39], ⟨259, true, (214829/1000000)⟩⟩, ⟨.polynomial 64, [6, 18, 15, 80, 41], ⟨127, true, (23379/250000)⟩⟩, ⟨.polynomial 47, [15, 77, 44, 3, 40], ⟨149, true, (4467/31250)⟩⟩, ⟨.polynomial 48, [16, 77, 82, 6, 40], ⟨147, true, (13671/100000)⟩⟩, ⟨.polynomial 49, [45, 88, 10, 16, 30, 8, 68], ⟨36, true, (113783/500000)⟩⟩, ⟨.polynomial 50, [46, 37, 84, 17, 24, 9, 69], ⟨37, true, (93443/500000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (93443/500000)⟩, ⟨36, true, (113783/500000)⟩, ⟨147, true, (13671/100000)⟩, ⟨149, true, (4467/31250)⟩, ⟨127, true, (23379/250000)⟩, ⟨259, true, (214829/1000000)⟩, ⟨45, true, (110497/500000)⟩, ⟨145, true, (127169/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 51, [6, 89, 83, 28, 15, 38, 73], ⟨257, true, (183749/1000000)⟩⟩, ⟨.polynomial 52, [7, 86, 42, 48, 94, 20, 45], ⟨47, true, (182609/1000000)⟩⟩, ⟨.polynomial 54, [83, 10, 5, 88, 85, 14, 47], ⟨369, true, (178653/1000000)⟩⟩, ⟨.polynomial 56, [13, 43, 23, 89, 14, 87, 49], ⟨256, true, (112033/1000000)⟩⟩, ⟨.polynomial 62, [14, 83, 23, 93, 15, 54, 74], ⟨379, true, (22367/200000)⟩⟩, ⟨.polynomial 57, [18, 84, 12, 0, 24, 40, 49], ⟨479, true, (187813/1000000)⟩⟩, ⟨.polynomial 20, [7, 100, 14], ⟨34, true, (414057/1000000)⟩⟩, ⟨.polynomial 22, [5, 32, 9], ⟨14, true, (422613/1000000)⟩⟩]
def state33 : List Endpoint := [⟨14, true, (422613/1000000)⟩, ⟨34, true, (414057/1000000)⟩, ⟨479, true, (187813/1000000)⟩, ⟨379, true, (22367/200000)⟩, ⟨256, true, (112033/1000000)⟩, ⟨369, true, (178653/1000000)⟩, ⟨47, true, (182609/1000000)⟩, ⟨257, true, (183749/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨14, true, (422613/1000000)⟩, ⟨34, true, (414057/1000000)⟩, ⟨479, true, (187813/1000000)⟩, ⟨379, true, (22367/200000)⟩, ⟨256, true, (112033/1000000)⟩, ⟨369, true, (178653/1000000)⟩, ⟨47, true, (182609/1000000)⟩, ⟨257, true, (183749/1000000)⟩, ⟨37, true, (93443/500000)⟩, ⟨36, true, (113783/500000)⟩, ⟨147, true, (13671/100000)⟩, ⟨149, true, (4467/31250)⟩, ⟨127, true, (23379/250000)⟩, ⟨259, true, (214829/1000000)⟩, ⟨45, true, (110497/500000)⟩, ⟨145, true, (127169/1000000)⟩, ⟨346, true, (93491/1000000)⟩, ⟨234, true, (55367/500000)⟩, ⟨123, true, (24111/200000)⟩, ⟨136, true, (84539/250000)⟩, ⟨59, true, (80427/250000)⟩, ⟨15, true, (62643/200000)⟩, ⟨24, true, (395291/1000000)⟩, ⟨134, true, (35051/50000)⟩, ⟨124, true, (35051/50000)⟩, ⟨236, true, (97039/1000000)⟩, ⟨157, true, (116921/1000000)⟩, ⟨17, true, (51647/500000)⟩, ⟨27, true, (5003/40000)⟩, ⟨26, true, (209291/1000000)⟩, ⟨267, true, (172151/1000000)⟩, ⟨67, true, (129/1000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 26, 27, 28, 29, 30, 33, 36, 37, 38, 39, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 23, [60, 4, 54], ⟨245, true, (298033/1000000)⟩⟩, ⟨.polynomial 24, [13, 31, 51], ⟨126, true, (358667/1000000)⟩⟩, ⟨.polynomial 63, [18, 58, 56], ⟨345, true, (279491/1000000)⟩⟩, ⟨.polynomial 26, [58, 6, 52], ⟨139, true, (59567/200000)⟩⟩, ⟨.polynomial 28, [25], ⟨13, true, (62643/200000)⟩⟩, ⟨.polynomial 29, [20], ⟨134, false, (872831/1000000)⟩⟩, ⟨.polynomial 29, [29], ⟨145, false, (14949/50000)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (720509/1000000)⟩⟩]
def state34 : List Endpoint := [⟨135, false, (720509/1000000)⟩, ⟨145, false, (14949/50000)⟩, ⟨134, false, (872831/1000000)⟩, ⟨13, true, (62643/200000)⟩, ⟨139, true, (59567/200000)⟩, ⟨345, true, (279491/1000000)⟩, ⟨126, true, (358667/1000000)⟩, ⟨245, true, (298033/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 68, 72, 37, 3, 26, 2], ⟨136, false, (289541/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [56, 69, 73, 38, 9, 33], ⟨146, true, (75723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [57, 70, 74, 39, 30, 23, 63], ⟨569, true, (70123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [57, 70, 73, 39, 25, 10, 64], ⟨457, true, (36889/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [57, 28, 76, 21, 33, 69, 27], ⟨156, true, (2427/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [57, 23, 40, 19, 80, 30, 31], ⟨237, true, (20423/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 40, 41, 77, 36, 13, 38], ⟨247, true, (23253/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [57, 41, 42, 78, 16, 12, 38], ⟨347, true, (45341/125000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (45341/125000)⟩, ⟨247, true, (23253/62500)⟩, ⟨237, true, (20423/200000)⟩, ⟨156, true, (2427/12500)⟩, ⟨457, true, (36889/250000)⟩, ⟨569, true, (70123/500000)⟩, ⟨146, true, (75723/500000)⟩, ⟨136, false, (289541/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 42, 43, 79, 80, 70, 6], ⟨467, true, (20247/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [49, 67, 48, 44, 37, 68, 6], ⟨579, true, (135979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [58, 8, 16, 78, 35, 41], ⟨346, true, (46757/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [58, 68, 78, 31, 44, 38, 24], ⟨367, true, (76277/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [58, 74, 76, 1, 15, 20, 41], ⟨16, true, (41889/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [59, 75, 77, 2, 29, 27, 84], ⟨67, true, (2027/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [60, 76, 78, 3, 8, 7, 29], ⟨267, true, (6903/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 13, 42, 4, 90, 45, 89], ⟨26, true, (105057/500000)⟩⟩]
def state36 : List Endpoint := [⟨26, true, (105057/500000)⟩, ⟨267, true, (6903/40000)⟩, ⟨67, true, (2027/15625)⟩, ⟨16, true, (41889/125000)⟩, ⟨367, true, (76277/500000)⟩, ⟨346, true, (46757/500000)⟩, ⟨579, true, (135979/1000000)⟩, ⟨467, true, (20247/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [18, 34, 79, 8, 91, 46, 90], ⟨27, true, (125209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [19, 35, 80, 9, 43, 49], ⟨127, true, (3743/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [20, 36, 81, 10, 63, 60], ⟨478, false, (38101/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [18, 77, 7, 82, 22, 6], ⟨17, true, (2603/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [19, 78, 8, 83, 20, 84], ⟨357, false, (118537/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [20, 79, 9, 84, 52, 19], ⟨147, true, (27381/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [21, 80, 10, 85, 87, 17], ⟨157, true, (58581/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [4, 79, 83, 14, 48, 17, 92], ⟨236, true, (19419/200000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (19419/200000)⟩, ⟨157, true, (58581/500000)⟩, ⟨147, true, (27381/200000)⟩, ⟨357, false, (118537/250000)⟩, ⟨17, true, (2603/25000)⟩, ⟨478, false, (38101/62500)⟩, ⟨127, true, (3743/40000)⟩, ⟨27, true, (125209/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨236, true, (19419/200000)⟩, ⟨157, true, (58581/500000)⟩, ⟨147, true, (27381/200000)⟩, ⟨357, false, (118537/250000)⟩, ⟨17, true, (2603/25000)⟩, ⟨127, true, (3743/40000)⟩, ⟨27, true, (125209/1000000)⟩, ⟨26, true, (105057/500000)⟩, ⟨267, true, (6903/40000)⟩, ⟨67, true, (2027/15625)⟩, ⟨16, true, (41889/125000)⟩, ⟨367, true, (76277/500000)⟩, ⟨346, true, (46757/500000)⟩, ⟨579, true, (135979/1000000)⟩, ⟨467, true, (20247/200000)⟩, ⟨247, true, (23253/62500)⟩, ⟨156, true, (2427/12500)⟩, ⟨457, true, (36889/250000)⟩, ⟨136, false, (289541/500000)⟩, ⟨135, false, (720509/1000000)⟩, ⟨145, false, (14949/50000)⟩, ⟨134, false, (872831/1000000)⟩, ⟨13, true, (62643/200000)⟩, ⟨139, true, (59567/200000)⟩, ⟨245, true, (298033/1000000)⟩, ⟨479, true, (187813/1000000)⟩, ⟨47, true, (182609/1000000)⟩, ⟨257, true, (183749/1000000)⟩, ⟨149, true, (4467/31250)⟩, ⟨234, true, (55367/500000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 23, 24, 25, 26, 27, 28, 31, 34, 38, 39, 43, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [14, 48], ⟨124, true, (140217/200000)⟩⟩, ⟨.polynomial 33, [15, 49], ⟨134, true, (140217/200000)⟩⟩, ⟨.polynomial 34, [9, 64, 60], ⟨24, true, (198057/500000)⟩⟩, ⟨.polynomial 36, [29, 7, 5], ⟨14, true, (211817/500000)⟩⟩, ⟨.polynomial 37, [65, 8, 5], ⟨15, true, (157141/500000)⟩⟩, ⟨.polynomial 38, [66, 65, 18], ⟨59, true, (321979/1000000)⟩⟩, ⟨.polynomial 58, [33, 11, 7], ⟨125, true, (197243/500000)⟩⟩, ⟨.polynomial 1, [19, 61, 59], ⟨345, true, (139757/500000)⟩⟩]
def state38 : List Endpoint := [⟨345, true, (139757/500000)⟩, ⟨125, true, (197243/500000)⟩, ⟨59, true, (321979/1000000)⟩, ⟨15, true, (157141/500000)⟩, ⟨14, true, (211817/500000)⟩, ⟨24, true, (198057/500000)⟩, ⟨134, true, (140217/200000)⟩, ⟨124, true, (140217/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 40, [61, 19, 56], ⟨136, true, (169277/500000)⟩⟩, ⟨.polynomial 42, [74, 7, 31, 38, 52], ⟨123, true, (120877/1000000)⟩⟩, ⟨.polynomial 7, [0, 66, 69, 8, 43], ⟨234, true, (55393/500000)⟩⟩, ⟨.polynomial 8, [7, 69, 73, 10, 56], ⟨146, true, (18949/125000)⟩⟩, ⟨.polynomial 60, [1, 0, 70, 10, 50], ⟨346, true, (93549/1000000)⟩⟩, ⟨.polynomial 61, [5, 41, 11, 64, 47], ⟨145, true, (31841/250000)⟩⟩, ⟨.polynomial 44, [77, 31, 75, 6, 17], ⟨45, true, (221433/1000000)⟩⟩, ⟨.polynomial 46, [39, 64, 8, 66, 35], ⟨259, true, (215413/1000000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (215413/1000000)⟩, ⟨45, true, (221433/1000000)⟩, ⟨145, true, (31841/250000)⟩, ⟨346, true, (93549/1000000)⟩, ⟨146, true, (18949/125000)⟩, ⟨234, true, (55393/500000)⟩, ⟨123, true, (120877/1000000)⟩, ⟨136, true, (169277/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 64, [6, 18, 15, 69, 37], ⟨127, true, (4683/50000)⟩⟩, ⟨.polynomial 47, [15, 66, 40, 3, 36], ⟨149, true, (7157/50000)⟩⟩, ⟨.polynomial 48, [16, 66, 71, 6, 36], ⟨147, true, (136939/1000000)⟩⟩, ⟨.polynomial 49, [41, 77, 10, 16, 29, 8, 57], ⟨36, true, (228593/1000000)⟩⟩, ⟨.polynomial 50, [42, 35, 73, 17, 24, 9, 58], ⟨37, true, (188141/1000000)⟩⟩, ⟨.polynomial 51, [6, 78, 72, 27, 15, 36, 62], ⟨257, true, (92069/500000)⟩⟩, ⟨.polynomial 52, [7, 75, 39, 44, 83, 20, 41], ⟨47, true, (91609/500000)⟩⟩, ⟨.polynomial 54, [72, 10, 5, 77, 74, 14, 43], ⟨369, true, (178933/1000000)⟩⟩]
def state40 : List Endpoint := [⟨369, true, (178933/1000000)⟩, ⟨47, true, (91609/500000)⟩, ⟨257, true, (92069/500000)⟩, ⟨37, true, (188141/1000000)⟩, ⟨36, true, (228593/1000000)⟩, ⟨147, true, (136939/1000000)⟩, ⟨149, true, (7157/50000)⟩, ⟨127, true, (4683/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 56, [13, 40, 23, 78, 14, 76, 45], ⟨256, true, (3507/31250)⟩⟩, ⟨.polynomial 62, [14, 72, 23, 82, 15, 50, 63], ⟨379, true, (28011/250000)⟩⟩, ⟨.polynomial 57, [18, 73, 12, 0, 24, 39, 45], ⟨479, true, (188197/1000000)⟩⟩, ⟨.polynomial 20, [7, 89, 14], ⟨34, true, (207571/500000)⟩⟩, ⟨.polynomial 22, [5, 32, 9], ⟨14, true, (424277/1000000)⟩⟩, ⟨.polynomial 23, [87, 4, 81], ⟨245, true, (18639/62500)⟩⟩, ⟨.polynomial 24, [13, 38, 78], ⟨126, true, (71847/200000)⟩⟩, ⟨.polynomial 63, [18, 85, 83], ⟨345, true, (279549/1000000)⟩⟩]
def state41 : List Endpoint := [⟨345, true, (279549/1000000)⟩, ⟨126, true, (71847/200000)⟩, ⟨245, true, (18639/62500)⟩, ⟨14, true, (424277/1000000)⟩, ⟨34, true, (207571/500000)⟩, ⟨479, true, (188197/1000000)⟩, ⟨379, true, (28011/250000)⟩, ⟨256, true, (3507/31250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 26, [85, 6, 79], ⟨139, true, (74511/250000)⟩⟩, ⟨.polynomial 28, [28], ⟨13, true, (157141/500000)⟩⟩, ⟨.polynomial 29, [20], ⟨134, false, (218159/250000)⟩⟩, ⟨.polynomial 29, [33], ⟨145, false, (59783/200000)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (720451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [82, 95, 99, 44, 3, 27, 2], ⟨136, false, (9043/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [83, 96, 100, 45, 9, 37], ⟨146, true, (151679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [84, 97, 101, 46, 33, 23, 90], ⟨569, true, (140361/1000000)⟩⟩]
def state42 : List Endpoint := [⟨569, true, (140361/1000000)⟩, ⟨146, true, (151679/1000000)⟩, ⟨136, false, (9043/15625)⟩, ⟨135, false, (720451/1000000)⟩, ⟨145, false, (59783/200000)⟩, ⟨134, false, (218159/250000)⟩, ⟨13, true, (157141/500000)⟩, ⟨139, true, (74511/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨569, true, (140361/1000000)⟩, ⟨146, true, (151679/1000000)⟩, ⟨136, false, (9043/15625)⟩, ⟨135, false, (720451/1000000)⟩, ⟨145, false, (59783/200000)⟩, ⟨134, false, (218159/250000)⟩, ⟨13, true, (157141/500000)⟩, ⟨139, true, (74511/250000)⟩, ⟨345, true, (279549/1000000)⟩, ⟨126, true, (71847/200000)⟩, ⟨245, true, (18639/62500)⟩, ⟨14, true, (424277/1000000)⟩, ⟨34, true, (207571/500000)⟩, ⟨479, true, (188197/1000000)⟩, ⟨369, true, (178933/1000000)⟩, ⟨47, true, (91609/500000)⟩, ⟨257, true, (92069/500000)⟩, ⟨37, true, (188141/1000000)⟩, ⟨36, true, (228593/1000000)⟩, ⟨147, true, (136939/1000000)⟩, ⟨149, true, (7157/50000)⟩, ⟨127, true, (4683/50000)⟩, ⟨45, true, (221433/1000000)⟩, ⟨145, true, (31841/250000)⟩, ⟨346, true, (93549/1000000)⟩, ⟨234, true, (55393/500000)⟩, ⟨123, true, (120877/1000000)⟩, ⟨136, true, (169277/500000)⟩, ⟨59, true, (321979/1000000)⟩, ⟨15, true, (157141/500000)⟩, ⟨24, true, (198057/500000)⟩, ⟨134, true, (140217/200000)⟩, ⟨124, true, (140217/200000)⟩, ⟨236, true, (19419/200000)⟩, ⟨157, true, (58581/500000)⟩, ⟨17, true, (2603/25000)⟩, ⟨27, true, (125209/1000000)⟩, ⟨67, true, (2027/15625)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 34, 35, 37, 38, 39, 40, 41, 44, 46, 49, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [52, 65, 68, 36, 22, 10, 59], ⟨457, true, (147659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [52, 25, 71, 19, 30, 64, 24], ⟨156, true, (48611/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [52, 21, 37, 17, 75, 27, 28], ⟨237, true, (51121/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 37, 38, 72, 33, 13, 35], ⟨247, true, (372369/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [52, 38, 39, 73, 16, 12, 35], ⟨347, true, (181509/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 39, 40, 74, 75, 65, 6], ⟨467, true, (25317/250000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [44, 62, 43, 41, 34, 63, 6], ⟨579, true, (27221/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 8, 16, 73, 32, 38], ⟨346, true, (2339/25000)⟩⟩]
def state43 : List Endpoint := [⟨346, true, (2339/25000)⟩, ⟨579, true, (27221/200000)⟩, ⟨467, true, (25317/250000)⟩, ⟨347, true, (181509/500000)⟩, ⟨247, true, (372369/1000000)⟩, ⟨237, true, (51121/500000)⟩, ⟨156, true, (48611/250000)⟩, ⟨457, true, (147659/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [53, 63, 73, 29, 41, 35, 22], ⟨367, true, (15273/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [53, 69, 71, 1, 15, 20, 38], ⟨16, true, (168149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [54, 70, 72, 2, 27, 25, 79], ⟨67, true, (130101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [55, 71, 73, 3, 8, 7, 27], ⟨267, true, (172801/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 13, 39, 4, 85, 42, 84], ⟨26, true, (105299/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [18, 32, 74, 8, 86, 43, 85], ⟨27, true, (125303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [19, 33, 75, 9, 40, 46], ⟨127, true, (18737/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [20, 34, 76, 10, 58, 55], ⟨478, false, (304739/500000)⟩⟩]
def state44 : List Endpoint := [⟨478, false, (304739/500000)⟩, ⟨127, true, (18737/200000)⟩, ⟨27, true, (125303/1000000)⟩, ⟨26, true, (105299/500000)⟩, ⟨267, true, (172801/1000000)⟩, ⟨67, true, (130101/1000000)⟩, ⟨16, true, (168149/500000)⟩, ⟨367, true, (15273/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [18, 72, 7, 77, 22, 6], ⟨17, true, (52271/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [19, 73, 8, 78, 20, 79], ⟨357, false, (29623/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [20, 74, 9, 79, 49, 19], ⟨147, true, (137031/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [21, 75, 10, 80, 82, 17], ⟨157, true, (58637/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [4, 74, 78, 14, 45, 17, 87], ⟨236, true, (24281/250000)⟩⟩, ⟨.polynomial 32, [15, 77], ⟨124, true, (350559/500000)⟩⟩, ⟨.polynomial 33, [16, 78], ⟨134, true, (350559/500000)⟩⟩, ⟨.polynomial 34, [10, 93, 89], ⟨24, true, (198299/500000)⟩⟩]
def state45 : List Endpoint := [⟨24, true, (198299/500000)⟩, ⟨134, true, (350559/500000)⟩, ⟨124, true, (350559/500000)⟩, ⟨236, true, (24281/250000)⟩, ⟨157, true, (58637/500000)⟩, ⟨147, true, (137031/1000000)⟩, ⟨357, false, (29623/62500)⟩, ⟨17, true, (52271/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 36, [39, 7, 5], ⟨14, true, (424791/1000000)⟩⟩, ⟨.polynomial 37, [94, 8, 5], ⟨15, true, (4919/15625)⟩⟩, ⟨.polynomial 38, [95, 94, 19], ⟨59, true, (64421/200000)⟩⟩, ⟨.polynomial 58, [43, 12, 7], ⟨125, true, (395097/1000000)⟩⟩, ⟨.polynomial 1, [20, 90, 88], ⟨345, true, (6989/25000)⟩⟩, ⟨.polynomial 40, [90, 20, 85], ⟨136, true, (33873/100000)⟩⟩, ⟨.polynomial 42, [103, 7, 36, 55, 81], ⟨123, true, (121043/1000000)⟩⟩, ⟨.polynomial 7, [0, 95, 98, 8, 72], ⟨234, true, (110813/1000000)⟩⟩]
def state46 : List Endpoint := [⟨234, true, (110813/1000000)⟩, ⟨123, true, (121043/1000000)⟩, ⟨136, true, (33873/100000)⟩, ⟨345, true, (6989/25000)⟩, ⟨125, true, (395097/1000000)⟩, ⟨59, true, (64421/200000)⟩, ⟨15, true, (4919/15625)⟩, ⟨14, true, (424791/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨234, true, (110813/1000000)⟩, ⟨123, true, (121043/1000000)⟩, ⟨136, true, (33873/100000)⟩, ⟨345, true, (6989/25000)⟩, ⟨125, true, (395097/1000000)⟩, ⟨59, true, (64421/200000)⟩, ⟨15, true, (4919/15625)⟩, ⟨14, true, (424791/1000000)⟩, ⟨24, true, (198299/500000)⟩, ⟨134, true, (350559/500000)⟩, ⟨124, true, (350559/500000)⟩, ⟨236, true, (24281/250000)⟩, ⟨157, true, (58637/500000)⟩, ⟨147, true, (137031/1000000)⟩, ⟨357, false, (29623/62500)⟩, ⟨17, true, (52271/500000)⟩, ⟨27, true, (125303/1000000)⟩, ⟨26, true, (105299/500000)⟩, ⟨267, true, (172801/1000000)⟩, ⟨67, true, (130101/1000000)⟩, ⟨16, true, (168149/500000)⟩, ⟨579, true, (27221/200000)⟩, ⟨247, true, (372369/1000000)⟩, ⟨156, true, (48611/250000)⟩, ⟨457, true, (147659/1000000)⟩, ⟨136, false, (9043/15625)⟩, ⟨135, false, (720451/1000000)⟩, ⟨145, false, (59783/200000)⟩, ⟨134, false, (218159/250000)⟩, ⟨13, true, (157141/500000)⟩, ⟨139, true, (74511/250000)⟩, ⟨245, true, (18639/62500)⟩, ⟨479, true, (188197/1000000)⟩, ⟨149, true, (7157/50000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 25, 28, 30, 31, 34, 35, 36, 37, 38, 39, 42, 45, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 8, [7, 62, 66, 10, 49], ⟨146, true, (18969/125000)⟩⟩, ⟨.polynomial 60, [1, 0, 63, 10, 43], ⟨346, true, (93577/1000000)⟩⟩, ⟨.polynomial 61, [5, 35, 11, 57, 40], ⟨145, true, (63721/500000)⟩⟩, ⟨.polynomial 44, [70, 27, 68, 6, 17], ⟨45, true, (221643/1000000)⟩⟩, ⟨.polynomial 46, [35, 57, 8, 59, 31], ⟨259, true, (215709/1000000)⟩⟩, ⟨.polynomial 64, [6, 18, 15, 62, 33], ⟨127, true, (2929/31250)⟩⟩, ⟨.polynomial 47, [15, 59, 36, 3, 32], ⟨149, true, (5729/40000)⟩⟩, ⟨.polynomial 48, [16, 59, 64, 6, 32], ⟨147, true, (17131/125000)⟩⟩]
def state47 : List Endpoint := [⟨147, true, (17131/125000)⟩, ⟨149, true, (5729/40000)⟩, ⟨127, true, (2929/31250)⟩, ⟨259, true, (215709/1000000)⟩, ⟨45, true, (221643/1000000)⟩, ⟨145, true, (63721/500000)⟩, ⟨346, true, (93577/1000000)⟩, ⟨146, true, (18969/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 49, [37, 70, 10, 16, 28, 8, 50], ⟨36, true, (229133/1000000)⟩⟩, ⟨.polynomial 50, [38, 31, 66, 17, 24, 9, 51], ⟨37, true, (188817/1000000)⟩⟩, ⟨.polynomial 51, [6, 71, 65, 26, 15, 32, 55], ⟨257, true, (92177/500000)⟩⟩, ⟨.polynomial 52, [7, 68, 35, 40, 76, 20, 37], ⟨47, true, (22941/125000)⟩⟩, ⟨.polynomial 54, [65, 10, 5, 70, 67, 14, 39], ⟨369, true, (89531/500000)⟩⟩, ⟨.polynomial 56, [13, 36, 23, 71, 14, 69, 41], ⟨256, true, (14039/125000)⟩⟩, ⟨.polynomial 62, [14, 65, 23, 75, 15, 46, 56], ⟨379, true, (112139/1000000)⟩⟩, ⟨.polynomial 57, [18, 66, 12, 0, 24, 36, 41], ⟨479, true, (23547/125000)⟩⟩]
def state48 : List Endpoint := [⟨479, true, (23547/125000)⟩, ⟨379, true, (112139/1000000)⟩, ⟨256, true, (14039/125000)⟩, ⟨369, true, (89531/500000)⟩, ⟨47, true, (22941/125000)⟩, ⟨257, true, (92177/500000)⟩, ⟨37, true, (188817/1000000)⟩, ⟨36, true, (229133/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 20, [7, 82, 14], ⟨34, true, (41571/100000)⟩⟩, ⟨.polynomial 22, [5, 32, 9], ⟨14, true, (212559/500000)⟩⟩, ⟨.polynomial 23, [80, 4, 74], ⟨245, true, (37289/125000)⟩⟩, ⟨.polynomial 24, [13, 37, 71], ⟨126, true, (359529/1000000)⟩⟩, ⟨.polynomial 63, [18, 78, 76], ⟨345, true, (279577/1000000)⟩⟩, ⟨.polynomial 26, [78, 6, 72], ⟨139, true, (298139/1000000)⟩⟩, ⟨.polynomial 28, [28], ⟨13, true, (4919/15625)⟩⟩, ⟨.polynomial 29, [20], ⟨134, false, (436279/500000)⟩⟩]
def state49 : List Endpoint := [⟨134, false, (436279/500000)⟩, ⟨13, true, (4919/15625)⟩, ⟨139, true, (298139/1000000)⟩, ⟨345, true, (279577/1000000)⟩, ⟨126, true, (359529/1000000)⟩, ⟨245, true, (37289/125000)⟩, ⟨14, true, (212559/500000)⟩, ⟨34, true, (41571/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 29, [33], ⟨145, false, (149441/500000)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (720423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [75, 88, 92, 43, 3, 27, 2], ⟨136, false, (578601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [76, 89, 93, 44, 9, 37], ⟨146, true, (151797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [77, 90, 94, 45, 33, 23, 83], ⟨569, true, (70209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [77, 90, 93, 45, 25, 10, 84], ⟨457, true, (36927/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [77, 28, 96, 21, 36, 89, 27], ⟨156, true, (48643/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [77, 23, 46, 19, 100, 31, 32], ⟨237, true, (25577/250000)⟩⟩]
def state50 : List Endpoint := [⟨237, true, (25577/250000)⟩, ⟨156, true, (48643/250000)⟩, ⟨457, true, (36927/250000)⟩, ⟨569, true, (70209/500000)⟩, ⟨146, true, (151797/1000000)⟩, ⟨136, false, (578601/1000000)⟩, ⟨135, false, (720423/1000000)⟩, ⟨145, false, (149441/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [76, 44, 47, 97, 40, 13, 42], ⟨247, true, (46567/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [77, 45, 48, 98, 16, 12, 42], ⟨347, true, (181583/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [78, 46, 49, 99, 100, 90, 6], ⟨467, true, (20257/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [69, 87, 54, 50, 40, 88, 6], ⟨579, true, (136167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [78, 8, 16, 98, 36, 45], ⟨346, true, (93583/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [78, 88, 98, 31, 48, 39, 24], ⟨367, true, (152811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [78, 94, 96, 1, 15, 20, 44], ⟨16, true, (168447/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [79, 95, 97, 2, 29, 27, 104], ⟨67, true, (65149/500000)⟩⟩]
def state51 : List Endpoint := [⟨67, true, (65149/500000)⟩, ⟨16, true, (168447/500000)⟩, ⟨367, true, (152811/1000000)⟩, ⟨346, true, (93583/1000000)⟩, ⟨579, true, (136167/1000000)⟩, ⟨467, true, (20257/200000)⟩, ⟨347, true, (181583/500000)⟩, ⟨247, true, (46567/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨67, true, (65149/500000)⟩, ⟨16, true, (168447/500000)⟩, ⟨367, true, (152811/1000000)⟩, ⟨346, true, (93583/1000000)⟩, ⟨579, true, (136167/1000000)⟩, ⟨467, true, (20257/200000)⟩, ⟨347, true, (181583/500000)⟩, ⟨247, true, (46567/125000)⟩, ⟨237, true, (25577/250000)⟩, ⟨156, true, (48643/250000)⟩, ⟨457, true, (36927/250000)⟩, ⟨146, true, (151797/1000000)⟩, ⟨136, false, (578601/1000000)⟩, ⟨135, false, (720423/1000000)⟩, ⟨145, false, (149441/500000)⟩, ⟨134, false, (436279/500000)⟩, ⟨13, true, (4919/15625)⟩, ⟨139, true, (298139/1000000)⟩, ⟨245, true, (37289/125000)⟩, ⟨479, true, (23547/125000)⟩, ⟨47, true, (22941/125000)⟩, ⟨257, true, (92177/500000)⟩, ⟨147, true, (17131/125000)⟩, ⟨149, true, (5729/40000)⟩, ⟨234, true, (110813/1000000)⟩, ⟨123, true, (121043/1000000)⟩, ⟨136, true, (33873/100000)⟩, ⟨24, true, (198299/500000)⟩, ⟨134, true, (350559/500000)⟩, ⟨124, true, (350559/500000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26007627453/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 21, 24, 28, 29, 32, 33, 40, 41, 42, 48, 49, 50, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [36, 52, 54, 3, 8, 7, 21], ⟨267, true, (86461/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 12, 27, 4, 66, 28, 65], ⟨26, true, (210857/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [17, 24, 55, 8, 67, 29, 66], ⟨27, true, (62679/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [18, 25, 56, 9, 28, 32], ⟨127, true, (46869/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [19, 26, 57, 10, 39, 36], ⟨478, false, (121883/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [17, 53, 7, 58, 21, 6], ⟨17, true, (419/4000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [18, 54, 8, 59, 19, 60], ⟨357, false, (94777/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [19, 55, 9, 60, 35, 18], ⟨147, true, (137091/1000000)⟩⟩]
def state52 : List Endpoint := [⟨147, true, (137091/1000000)⟩, ⟨357, false, (94777/200000)⟩, ⟨17, true, (419/4000)⟩, ⟨478, false, (121883/200000)⟩, ⟨127, true, (46869/500000)⟩, ⟨27, true, (62679/500000)⟩, ⟨26, true, (210857/1000000)⟩, ⟨267, true, (86461/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [20, 56, 10, 61, 63, 17], ⟨157, true, (58663/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [4, 55, 59, 14, 33, 17, 68], ⟨236, true, (48569/500000)⟩⟩, ⟨.polynomial 32, [15, 58], ⟨124, true, (140227/200000)⟩⟩, ⟨.polynomial 33, [16, 59], ⟨134, true, (140227/200000)⟩⟩, ⟨.polynomial 34, [10, 74, 70], ⟨24, true, (396857/1000000)⟩⟩, ⟨.polynomial 36, [33, 7, 5], ⟨14, true, (425369/1000000)⟩⟩, ⟨.polynomial 37, [75, 8, 5], ⟨15, true, (78769/250000)⟩⟩, ⟨.polynomial 38, [76, 75, 19], ⟨59, true, (322167/1000000)⟩⟩]
def state53 : List Endpoint := [⟨59, true, (322167/1000000)⟩, ⟨15, true, (78769/250000)⟩, ⟨14, true, (425369/1000000)⟩, ⟨24, true, (396857/1000000)⟩, ⟨134, true, (140227/200000)⟩, ⟨124, true, (140227/200000)⟩, ⟨236, true, (48569/500000)⟩, ⟨157, true, (58663/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 58, [37, 12, 7], ⟨125, true, (197709/500000)⟩⟩, ⟨.polynomial 1, [20, 71, 69], ⟨345, true, (279583/1000000)⟩⟩, ⟨.polynomial 40, [71, 20, 66], ⟨136, true, (338811/1000000)⟩⟩, ⟨.polynomial 42, [84, 7, 35, 43, 62], ⟨123, true, (121127/1000000)⟩⟩, ⟨.polynomial 7, [0, 76, 79, 8, 53], ⟨234, true, (55413/500000)⟩⟩, ⟨.polynomial 7, [1, 77, 80, 9, 60], ⟨138, true, (57933/500000)⟩⟩, ⟨.polynomial 8, [8, 80, 84, 11, 67], ⟨146, true, (151833/1000000)⟩⟩, ⟨.polynomial 60, [2, 0, 81, 11, 61], ⟨346, true, (93591/1000000)⟩⟩]
def state54 : List Endpoint := [⟨346, true, (93591/1000000)⟩, ⟨146, true, (151833/1000000)⟩, ⟨138, true, (57933/500000)⟩, ⟨234, true, (55413/500000)⟩, ⟨123, true, (121127/1000000)⟩, ⟨136, true, (338811/1000000)⟩, ⟨345, true, (279583/1000000)⟩, ⟨125, true, (197709/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 61, [6, 47, 12, 75, 58], ⟨145, true, (127477/1000000)⟩⟩, ⟨.polynomial 44, [88, 35, 86, 7, 18], ⟨45, true, (110871/500000)⟩⟩, ⟨.polynomial 46, [44, 75, 9, 77, 40], ⟨259, true, (10793/50000)⟩⟩, ⟨.polynomial 64, [7, 19, 16, 80, 42], ⟨127, true, (93759/1000000)⟩⟩, ⟨.polynomial 47, [16, 77, 45, 3, 41], ⟨149, true, (28653/200000)⟩⟩, ⟨.polynomial 48, [17, 77, 82, 6, 41], ⟨147, true, (137099/1000000)⟩⟩, ⟨.polynomial 49, [46, 88, 11, 17, 31, 9, 68], ⟨36, true, (229407/1000000)⟩⟩, ⟨.polynomial 50, [47, 38, 84, 18, 25, 10, 69], ⟨37, true, (189159/1000000)⟩⟩]
def state55 : List Endpoint := [⟨37, true, (189159/1000000)⟩, ⟨36, true, (229407/1000000)⟩, ⟨147, true, (137099/1000000)⟩, ⟨149, true, (28653/200000)⟩, ⟨127, true, (93759/1000000)⟩, ⟨259, true, (10793/50000)⟩, ⟨45, true, (110871/500000)⟩, ⟨145, true, (127477/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [6, 89, 83, 29, 16, 39, 73], ⟨257, true, (36893/200000)⟩⟩, ⟨.polynomial 52, [7, 86, 43, 49, 94, 21, 46], ⟨47, true, (183681/1000000)⟩⟩, ⟨.polynomial 54, [83, 10, 5, 88, 85, 15, 48], ⟨369, true, (44781/250000)⟩⟩, ⟨.polynomial 56, [14, 44, 24, 89, 15, 87, 50], ⟨256, true, (3511/31250)⟩⟩, ⟨.polynomial 62, [15, 83, 24, 93, 16, 55, 74], ⟨379, true, (22437/200000)⟩⟩, ⟨.polynomial 57, [19, 84, 12, 0, 25, 41, 50], ⟨479, true, (188463/1000000)⟩⟩, ⟨.polynomial 20, [7, 100, 14], ⟨34, true, (207999/500000)⟩⟩, ⟨.polynomial 22, [5, 33, 9], ⟨14, true, (42553/100000)⟩⟩]
def state56 : List Endpoint := [⟨14, true, (42553/100000)⟩, ⟨34, true, (207999/500000)⟩, ⟨479, true, (188463/1000000)⟩, ⟨379, true, (22437/200000)⟩, ⟨256, true, (3511/31250)⟩, ⟨369, true, (44781/250000)⟩, ⟨47, true, (183681/1000000)⟩, ⟨257, true, (36893/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨14, true, (42553/100000)⟩, ⟨34, true, (207999/500000)⟩, ⟨479, true, (188463/1000000)⟩, ⟨379, true, (22437/200000)⟩, ⟨256, true, (3511/31250)⟩, ⟨369, true, (44781/250000)⟩, ⟨47, true, (183681/1000000)⟩, ⟨257, true, (36893/200000)⟩, ⟨37, true, (189159/1000000)⟩, ⟨36, true, (229407/1000000)⟩, ⟨147, true, (137099/1000000)⟩, ⟨149, true, (28653/200000)⟩, ⟨127, true, (93759/1000000)⟩, ⟨259, true, (10793/50000)⟩, ⟨45, true, (110871/500000)⟩, ⟨145, true, (127477/1000000)⟩, ⟨346, true, (93591/1000000)⟩, ⟨138, true, (57933/500000)⟩, ⟨234, true, (55413/500000)⟩, ⟨123, true, (121127/1000000)⟩, ⟨136, true, (338811/1000000)⟩, ⟨59, true, (322167/1000000)⟩, ⟨15, true, (78769/250000)⟩, ⟨24, true, (396857/1000000)⟩, ⟨134, true, (140227/200000)⟩, ⟨124, true, (140227/200000)⟩, ⟨236, true, (48569/500000)⟩, ⟨157, true, (58663/500000)⟩, ⟨17, true, (419/4000)⟩, ⟨27, true, (62679/500000)⟩, ⟨26, true, (210857/1000000)⟩, ⟨267, true, (86461/500000)⟩, ⟨67, true, (65149/500000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 27, 28, 29, 30, 31, 34, 37, 38, 39, 40, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 23, [59, 4, 53], ⟨245, true, (18647/62500)⟩⟩, ⟨.polynomial 24, [13, 32, 50], ⟨126, true, (359681/1000000)⟩⟩, ⟨.polynomial 63, [18, 57, 55], ⟨345, true, (279591/1000000)⟩⟩, ⟨.polynomial 26, [57, 6, 51], ⟨139, true, (59637/200000)⟩⟩, ⟨.polynomial 28, [26], ⟨13, true, (78769/250000)⟩⟩, ⟨.polynomial 29, [20], ⟨134, false, (872523/1000000)⟩⟩, ⟨.polynomial 29, [30], ⟨145, false, (59773/200000)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (720409/1000000)⟩⟩]
def state57 : List Endpoint := [⟨135, false, (720409/1000000)⟩, ⟨145, false, (59773/200000)⟩, ⟨134, false, (872523/1000000)⟩, ⟨13, true, (78769/250000)⟩, ⟨139, true, (59637/200000)⟩, ⟨345, true, (279591/1000000)⟩, ⟨126, true, (359681/1000000)⟩, ⟨245, true, (18647/62500)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [54, 67, 71, 38, 3, 27, 2], ⟨136, false, (578529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [55, 68, 72, 39, 9, 34], ⟨146, true, (75927/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 69, 73, 40, 31, 23, 62], ⟨569, true, (140447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [56, 69, 72, 40, 25, 10, 63], ⟨457, true, (147731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 28, 75, 21, 34, 68, 27], ⟨156, true, (194631/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [56, 23, 41, 19, 79, 31, 32], ⟨237, true, (102341/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 41, 42, 76, 37, 13, 39], ⟨247, true, (372619/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [57, 42, 43, 77, 16, 12, 39], ⟨347, true, (9081/25000)⟩⟩]
def state58 : List Endpoint := [⟨347, true, (9081/25000)⟩, ⟨247, true, (372619/1000000)⟩, ⟨237, true, (102341/1000000)⟩, ⟨156, true, (194631/1000000)⟩, ⟨457, true, (147731/1000000)⟩, ⟨569, true, (140447/1000000)⟩, ⟨146, true, (75927/500000)⟩, ⟨136, false, (578529/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 43, 44, 78, 79, 69, 6], ⟨467, true, (101293/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [50, 66, 49, 45, 38, 67, 6], ⟨579, true, (136197/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [59, 8, 16, 77, 36, 42], ⟨346, true, (46797/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 9, 17, 78, 79, 76, 36], ⟨368, true, (47713/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [60, 68, 78, 32, 46, 40, 25], ⟨367, true, (3057/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [60, 74, 76, 2, 16, 21, 43], ⟨16, true, (10537/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [61, 75, 77, 3, 30, 28, 84], ⟨67, true, (65199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [62, 76, 78, 4, 9, 8, 30], ⟨267, true, (172983/1000000)⟩⟩]
def state59 : List Endpoint := [⟨267, true, (172983/1000000)⟩, ⟨67, true, (65199/500000)⟩, ⟨16, true, (10537/31250)⟩, ⟨367, true, (3057/20000)⟩, ⟨368, true, (47713/500000)⟩, ⟨346, true, (46797/500000)⟩, ⟨579, true, (136197/1000000)⟩, ⟨467, true, (101293/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 14, 44, 5, 90, 47, 89], ⟨26, true, (210991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [19, 35, 79, 9, 91, 48, 90], ⟨27, true, (125387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [20, 36, 80, 10, 45, 51], ⟨127, true, (23441/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [21, 37, 81, 11, 65, 62], ⟨478, false, (304693/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [19, 77, 7, 82, 23, 6], ⟨17, true, (26213/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [20, 78, 8, 83, 21, 84], ⟨357, false, (118461/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 79, 9, 84, 54, 20], ⟨147, true, (857/6250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [22, 80, 10, 85, 87, 18], ⟨157, true, (2347/20000)⟩⟩]
def state60 : List Endpoint := [⟨157, true, (2347/20000)⟩, ⟨147, true, (857/6250)⟩, ⟨357, false, (118461/250000)⟩, ⟨17, true, (26213/250000)⟩, ⟨478, false, (304693/500000)⟩, ⟨127, true, (23441/250000)⟩, ⟨27, true, (125387/1000000)⟩, ⟨26, true, (210991/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨157, true, (2347/20000)⟩, ⟨147, true, (857/6250)⟩, ⟨357, false, (118461/250000)⟩, ⟨17, true, (26213/250000)⟩, ⟨478, false, (304693/500000)⟩, ⟨127, true, (23441/250000)⟩, ⟨27, true, (125387/1000000)⟩, ⟨26, true, (210991/1000000)⟩, ⟨267, true, (172983/1000000)⟩, ⟨67, true, (65199/500000)⟩, ⟨16, true, (10537/31250)⟩, ⟨367, true, (3057/20000)⟩, ⟨368, true, (47713/500000)⟩, ⟨346, true, (46797/500000)⟩, ⟨579, true, (136197/1000000)⟩, ⟨467, true, (101293/1000000)⟩, ⟨237, true, (102341/1000000)⟩, ⟨156, true, (194631/1000000)⟩, ⟨457, true, (147731/1000000)⟩, ⟨136, false, (578529/1000000)⟩, ⟨135, false, (720409/1000000)⟩, ⟨145, false, (59773/200000)⟩, ⟨134, false, (872523/1000000)⟩, ⟨13, true, (78769/250000)⟩, ⟨139, true, (59637/200000)⟩, ⟨245, true, (18647/62500)⟩, ⟨479, true, (188463/1000000)⟩, ⟨47, true, (183681/1000000)⟩, ⟨257, true, (36893/200000)⟩, ⟨149, true, (28653/200000)⟩, ⟨234, true, (55413/500000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 23, 24, 25, 26, 27, 28, 31, 34, 38, 39, 43, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [4, 45, 49, 15, 30, 16, 58], ⟨236, true, (48573/500000)⟩⟩, ⟨.polynomial 32, [16, 48], ⟨124, true, (701143/1000000)⟩⟩, ⟨.polynomial 33, [17, 49], ⟨134, true, (701143/1000000)⟩⟩, ⟨.polynomial 34, [10, 64, 60], ⟨24, true, (396991/1000000)⟩⟩, ⟨.polynomial 36, [31, 7, 5], ⟨14, true, (425653/1000000)⟩⟩, ⟨.polynomial 37, [65, 8, 5], ⟨15, true, (157601/500000)⟩⟩, ⟨.polynomial 38, [66, 65, 20], ⟨59, true, (322197/1000000)⟩⟩, ⟨.polynomial 58, [35, 12, 7], ⟨125, true, (395579/1000000)⟩⟩]
def state61 : List Endpoint := [⟨125, true, (395579/1000000)⟩, ⟨59, true, (322197/1000000)⟩, ⟨15, true, (157601/500000)⟩, ⟨14, true, (425653/1000000)⟩, ⟨24, true, (396991/1000000)⟩, ⟨134, true, (701143/1000000)⟩, ⟨124, true, (701143/1000000)⟩, ⟨236, true, (48573/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 1, [21, 61, 59], ⟨345, true, (139797/500000)⟩⟩, ⟨.polynomial 40, [61, 20, 56], ⟨136, true, (6777/20000)⟩⟩, ⟨.polynomial 42, [74, 7, 33, 40, 52], ⟨123, true, (7573/62500)⟩⟩, ⟨.polynomial 7, [0, 66, 69, 8, 45], ⟨234, true, (110833/1000000)⟩⟩, ⟨.polynomial 8, [7, 69, 73, 10, 56], ⟨146, true, (2373/15625)⟩⟩, ⟨.polynomial 60, [1, 0, 70, 10, 52], ⟨346, true, (46799/500000)⟩⟩, ⟨.polynomial 61, [5, 43, 11, 64, 49], ⟨145, true, (127493/1000000)⟩⟩, ⟨.polynomial 44, [77, 33, 75, 6, 17], ⟨45, true, (221789/1000000)⟩⟩]
def state62 : List Endpoint := [⟨45, true, (221789/1000000)⟩, ⟨145, true, (127493/1000000)⟩, ⟨346, true, (46799/500000)⟩, ⟨146, true, (2373/15625)⟩, ⟨234, true, (110833/1000000)⟩, ⟨123, true, (7573/62500)⟩, ⟨136, true, (6777/20000)⟩, ⟨345, true, (139797/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 46, [41, 64, 8, 66, 37], ⟨259, true, (43187/200000)⟩⟩, ⟨.polynomial 64, [6, 18, 15, 69, 39], ⟨127, true, (3751/40000)⟩⟩, ⟨.polynomial 47, [15, 66, 42, 3, 38], ⟨149, true, (143283/1000000)⟩⟩, ⟨.polynomial 48, [16, 66, 71, 6, 38], ⟨147, true, (34281/250000)⟩⟩, ⟨.polynomial 49, [43, 77, 10, 16, 30, 8, 59], ⟨36, true, (229543/1000000)⟩⟩, ⟨.polynomial 52, [5, 73, 39, 44, 81, 18, 41], ⟨47, true, (36751/200000)⟩⟩, ⟨.polynomial 54, [70, 8, 3, 75, 72, 12, 43], ⟨369, true, (89577/500000)⟩⟩, ⟨.polynomial 56, [11, 40, 21, 76, 12, 74, 45], ⟨256, true, (112371/1000000)⟩⟩]
def state63 : List Endpoint := [⟨256, true, (112371/1000000)⟩, ⟨369, true, (89577/500000)⟩, ⟨47, true, (36751/200000)⟩, ⟨36, true, (229543/1000000)⟩, ⟨147, true, (34281/250000)⟩, ⟨149, true, (143283/1000000)⟩, ⟨127, true, (3751/40000)⟩, ⟨259, true, (43187/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 62, [12, 70, 21, 80, 13, 50, 63], ⟨379, true, (112207/1000000)⟩⟩, ⟨.polynomial 20, [4, 86, 11], ⟨34, true, (416141/1000000)⟩⟩, ⟨.polynomial 22, [4, 29, 6], ⟨14, true, (425731/1000000)⟩⟩, ⟨.polynomial 23, [84, 3, 78], ⟨245, true, (298371/1000000)⟩⟩, ⟨.polynomial 24, [10, 36, 75], ⟨126, true, (179879/500000)⟩⟩, ⟨.polynomial 63, [15, 82, 80], ⟨345, true, (139799/500000)⟩⟩, ⟨.polynomial 26, [82, 5, 76], ⟨139, true, (298207/1000000)⟩⟩, ⟨.polynomial 28, [25], ⟨13, true, (157601/500000)⟩⟩]
def state64 : List Endpoint := [⟨13, true, (157601/500000)⟩, ⟨139, true, (298207/1000000)⟩, ⟨345, true, (139799/500000)⟩, ⟨126, true, (179879/500000)⟩, ⟨245, true, (298371/1000000)⟩, ⟨14, true, (425731/1000000)⟩, ⟨34, true, (416141/1000000)⟩, ⟨379, true, (112207/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 29, [17], ⟨134, false, (872507/1000000)⟩⟩, ⟨.polynomial 29, [30], ⟨145, false, (298857/1000000)⟩⟩, ⟨.polynomial 30, [4], ⟨135, false, (360201/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [79, 92, 96, 42, 3, 24, 2], ⟨136, false, (115699/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [80, 93, 97, 43, 9, 34], ⟨146, true, (151883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [81, 94, 98, 44, 30, 20, 87], ⟨569, true, (140461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [81, 94, 97, 44, 22, 10, 88], ⟨457, true, (73871/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [81, 25, 100, 18, 33, 93, 24], ⟨156, true, (194659/1000000)⟩⟩]
def state65 : List Endpoint := [⟨156, true, (194659/1000000)⟩, ⟨457, true, (73871/500000)⟩, ⟨569, true, (140461/1000000)⟩, ⟨146, true, (151883/1000000)⟩, ⟨136, false, (115699/200000)⟩, ⟨135, false, (360201/500000)⟩, ⟨145, false, (298857/1000000)⟩, ⟨134, false, (872507/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨156, true, (194659/1000000)⟩, ⟨457, true, (73871/500000)⟩, ⟨569, true, (140461/1000000)⟩, ⟨146, true, (151883/1000000)⟩, ⟨136, false, (115699/200000)⟩, ⟨135, false, (360201/500000)⟩, ⟨145, false, (298857/1000000)⟩, ⟨134, false, (872507/1000000)⟩, ⟨13, true, (157601/500000)⟩, ⟨139, true, (298207/1000000)⟩, ⟨345, true, (139799/500000)⟩, ⟨126, true, (179879/500000)⟩, ⟨245, true, (298371/1000000)⟩, ⟨14, true, (425731/1000000)⟩, ⟨34, true, (416141/1000000)⟩, ⟨369, true, (89577/500000)⟩, ⟨47, true, (36751/200000)⟩, ⟨36, true, (229543/1000000)⟩, ⟨147, true, (34281/250000)⟩, ⟨149, true, (143283/1000000)⟩, ⟨127, true, (3751/40000)⟩, ⟨234, true, (110833/1000000)⟩, ⟨123, true, (7573/62500)⟩, ⟨136, true, (6777/20000)⟩, ⟨59, true, (322197/1000000)⟩, ⟨15, true, (157601/500000)⟩, ⟨24, true, (396991/1000000)⟩, ⟨134, true, (701143/1000000)⟩, ⟨124, true, (701143/1000000)⟩, ⟨236, true, (48573/500000)⟩, ⟨157, true, (2347/20000)⟩, ⟨17, true, (26213/250000)⟩, ⟨67, true, (65199/500000)⟩, ⟨368, true, (47713/500000)⟩, ⟨16, false, (24337/40000)⟩, ⟨346, false, (139313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨348, false, (43907157/125500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 28, 29, 30, 33, 34, 36, 37, 38, 39, 40, 43, 49, 52, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [44, 18, 31, 16, 66, 21, 22], ⟨237, true, (102357/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [44, 31, 32, 63, 27, 13, 29], ⟨247, true, (372661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [45, 32, 33, 64, 16, 12, 29], ⟨347, true, (90819/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 33, 34, 65, 66, 56, 6], ⟨467, true, (101297/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [38, 53, 36, 35, 28, 54, 6], ⟨579, true, (34053/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [47, 8, 16, 64, 26, 32], ⟨346, true, (117/1250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [47, 54, 64, 26, 35, 29, 21], ⟨367, true, (152869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [47, 60, 62, 1, 15, 20, 32], ⟨16, true, (13493/40000)⟩⟩]
def state66 : List Endpoint := [⟨16, true, (13493/40000)⟩, ⟨367, true, (152869/1000000)⟩, ⟨346, true, (117/1250)⟩, ⟨579, true, (34053/250000)⟩, ⟨467, true, (101297/1000000)⟩, ⟨347, true, (90819/250000)⟩, ⟨247, true, (372661/1000000)⟩, ⟨237, true, (102357/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 11, 31, 2, 74, 34, 73], ⟨26, true, (211059/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [16, 27, 63, 6, 75, 35, 74], ⟨27, true, (62701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, false⟩, [17, 28, 64, 7, 49, 46], ⟨478, false, (152343/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [15, 60, 4, 65, 19, 3], ⟨17, true, (104901/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [16, 61, 5, 66, 19, 47], ⟨347, false, (19899/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [17, 62, 6, 67, 18, 68], ⟨357, false, (18953/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 63, 7, 68, 41, 17], ⟨147, true, (68567/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 64, 8, 69, 71, 15], ⟨157, true, (117361/1000000)⟩⟩]
def state67 : List Endpoint := [⟨157, true, (117361/1000000)⟩, ⟨147, true, (68567/500000)⟩, ⟨357, false, (18953/40000)⟩, ⟨347, false, (19899/31250)⟩, ⟨17, true, (104901/1000000)⟩, ⟨478, false, (152343/250000)⟩, ⟨27, true, (62701/500000)⟩, ⟨26, true, (211059/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨157, true, (117361/1000000)⟩, ⟨147, true, (68567/500000)⟩, ⟨357, false, (18953/40000)⟩, ⟨347, false, (19899/31250)⟩, ⟨17, true, (104901/1000000)⟩, ⟨478, false, (152343/250000)⟩, ⟨27, true, (62701/500000)⟩, ⟨26, true, (211059/1000000)⟩, ⟨367, true, (152869/1000000)⟩, ⟨346, true, (117/1250)⟩, ⟨579, true, (34053/250000)⟩, ⟨467, true, (101297/1000000)⟩, ⟨247, true, (372661/1000000)⟩, ⟨237, true, (102357/1000000)⟩, ⟨457, true, (73871/500000)⟩, ⟨136, false, (115699/200000)⟩, ⟨135, false, (360201/500000)⟩, ⟨145, false, (298857/1000000)⟩, ⟨134, false, (872507/1000000)⟩, ⟨13, true, (157601/500000)⟩, ⟨139, true, (298207/1000000)⟩, ⟨47, true, (36751/200000)⟩, ⟨36, true, (229543/1000000)⟩, ⟨149, true, (143283/1000000)⟩, ⟨234, true, (110833/1000000)⟩, ⟨368, true, (47713/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 20, 21, 22, 23, 24, 25, 32, 33, 35, 37, 49, 53, 54, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [5, 33, 37, 11, 24, 13, 45], ⟨236, true, (97149/1000000)⟩⟩, ⟨.polynomial 32, [12, 36], ⟨124, true, (701147/1000000)⟩⟩, ⟨.polynomial 33, [13, 37], ⟨134, true, (701147/1000000)⟩⟩, ⟨.polynomial 34, [10, 51, 47], ⟨24, true, (397059/1000000)⟩⟩, ⟨.polynomial 35, [10, 50, 47], ⟨29, true, (155701/500000)⟩⟩, ⟨.polynomial 65, [27, 53, 14], ⟨34, true, (416143/1000000)⟩⟩, ⟨.polynomial 36, [27, 10, 7], ⟨14, true, (42579/100000)⟩⟩, ⟨.polynomial 37, [54, 11, 7], ⟨15, true, (157631/500000)⟩⟩]
def state68 : List Endpoint := [⟨15, true, (157631/500000)⟩, ⟨14, true, (42579/100000)⟩, ⟨34, true, (416143/1000000)⟩, ⟨29, true, (155701/500000)⟩, ⟨24, true, (397059/1000000)⟩, ⟨134, true, (701147/1000000)⟩, ⟨124, true, (701147/1000000)⟩, ⟨236, true, (97149/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 38, [55, 54, 18], ⟨59, true, (80553/250000)⟩⟩, ⟨.polynomial 1, [18, 50, 48], ⟨345, true, (699/2500)⟩⟩, ⟨.polynomial 40, [50, 18, 45], ⟨136, true, (338869/1000000)⟩⟩, ⟨.polynomial 66, [22, 48, 44], ⟨478, true, (287297/1000000)⟩⟩, ⟨.polynomial 42, [62, 9, 31, 36, 43], ⟨123, true, (30297/250000)⟩⟩, ⟨.polynomial 7, [0, 55, 58, 10, 39], ⟨234, true, (27709/250000)⟩⟩, ⟨.polynomial 8, [7, 58, 62, 12, 46], ⟨146, true, (151891/1000000)⟩⟩, ⟨.polynomial 60, [1, 0, 59, 12, 45], ⟨346, true, (46801/500000)⟩⟩]
def state69 : List Endpoint := [⟨346, true, (46801/500000)⟩, ⟨146, true, (151891/1000000)⟩, ⟨234, true, (27709/250000)⟩, ⟨123, true, (30297/250000)⟩, ⟨478, true, (287297/1000000)⟩, ⟨136, true, (338869/1000000)⟩, ⟨345, true, (699/2500)⟩, ⟨59, true, (80553/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 61, [6, 39, 13, 54, 43], ⟨145, true, (127501/1000000)⟩⟩, ⟨.polynomial 44, [66, 31, 64, 7, 19], ⟨45, true, (221811/1000000)⟩⟩, ⟨.polynomial 64, [5, 19, 16, 58, 36], ⟨127, true, (46891/500000)⟩⟩, ⟨.polynomial 47, [16, 55, 39, 2, 35], ⟨149, true, (35823/250000)⟩⟩, ⟨.polynomial 48, [17, 55, 60, 5, 35], ⟨147, true, (8571/62500)⟩⟩, ⟨.polynomial 50, [40, 33, 61, 17, 25, 7, 51], ⟨37, true, (18941/100000)⟩⟩, ⟨.polynomial 52, [4, 62, 36, 41, 69, 19, 38], ⟨47, true, (183791/1000000)⟩⟩, ⟨.polynomial 54, [59, 7, 3, 64, 61, 12, 40], ⟨369, true, (179169/1000000)⟩⟩]
def state70 : List Endpoint := [⟨369, true, (179169/1000000)⟩, ⟨47, true, (183791/1000000)⟩, ⟨37, true, (18941/100000)⟩, ⟨147, true, (8571/62500)⟩, ⟨149, true, (35823/250000)⟩, ⟨127, true, (46891/500000)⟩, ⟨45, true, (221811/1000000)⟩, ⟨145, true, (127501/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨369, true, (179169/1000000)⟩, ⟨47, true, (183791/1000000)⟩, ⟨37, true, (18941/100000)⟩, ⟨147, true, (8571/62500)⟩, ⟨127, true, (46891/500000)⟩, ⟨145, true, (127501/1000000)⟩, ⟨346, true, (46801/500000)⟩, ⟨123, true, (30297/250000)⟩, ⟨478, true, (287297/1000000)⟩, ⟨136, true, (338869/1000000)⟩, ⟨59, true, (80553/250000)⟩, ⟨15, true, (157631/500000)⟩, ⟨34, true, (416143/1000000)⟩, ⟨29, true, (155701/500000)⟩, ⟨134, true, (701147/1000000)⟩, ⟨124, true, (701147/1000000)⟩, ⟨236, true, (97149/1000000)⟩, ⟨347, false, (19899/31250)⟩, ⟨17, true, (104901/1000000)⟩, ⟨26, true, (211059/1000000)⟩, ⟨368, true, (47713/500000)⟩, ⟨345, false, (232313/500000)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 5, 7, 8, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 27, 28, 31, 49, 52, 53, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 67, [12, 24, 1, 20, 2, 28, 17], ⟨68, true, (115983/1000000)⟩⟩, ⟨.polynomial 22, [2, 19, 4], ⟨14, true, (106457/250000)⟩⟩, ⟨.polynomial 63, [8, 33, 31], ⟨345, true, (139801/500000)⟩⟩, ⟨.polynomial 28, [14], ⟨13, true, (157631/500000)⟩⟩, ⟨.polynomial 29, [9], ⟨134, false, (872499/1000000)⟩⟩, ⟨.polynomial 30, [2], ⟨135, false, (360199/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [29, 40, 43, 25, 2, 13, 1], ⟨136, false, (289239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [30, 41, 44, 26, 5, 22], ⟨146, true, (18987/125000)⟩⟩]
def state71 : List Endpoint := [⟨146, true, (18987/125000)⟩, ⟨136, false, (289239/500000)⟩, ⟨135, false, (360199/500000)⟩, ⟨134, false, (872499/1000000)⟩, ⟨13, true, (157631/500000)⟩, ⟨345, true, (139801/500000)⟩, ⟨14, true, (106457/250000)⟩, ⟨68, true, (115983/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [30, 33, 41, 12, 24, 17, 8], ⟨367, true, (76439/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [30, 38, 40, 15, 5, 7, 20], ⟨16, true, (21087/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [3, 36, 1, 40, 6, 0], ⟨17, true, (4197/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [4, 37, 2, 41, 25, 3], ⟨147, true, (6857/50000)⟩⟩]
def state72 : List Endpoint := [⟨147, true, (6857/50000)⟩, ⟨17, true, (4197/40000)⟩, ⟨16, true, (21087/62500)⟩, ⟨367, true, (76439/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-155701/500000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-106457/250000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-80553/250000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-701147/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((360199/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-21087/62500),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-287297/1000000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-4197/40000),[])]
def factor11 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-18987/125000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-6857/50000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-115983/1000000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [((360199/500000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor27 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (155701/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((155701/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (106457/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((106457/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (80553/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((80553/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨134, true, (701147/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((701147/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (360199/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((360199/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (21087/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((21087/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (287297/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((287297/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (4197/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((4197/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (18987/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((18987/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (6857/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((6857/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (115983/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((115983/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have he := hb (⟨345, true, (139801/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((139801/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((129379/1000000),(447839/1000000)), ((76987/500000),(281041/500000)), ((282153/500000),(872721/1000000)), ((282153/500000),(424737/500000)), ((282153/500000),(424737/500000)), ((282153/500000),(217919/250000)), ((650667/1000000),(220/251)), ((312213/1000000),(712319/1000000)), ((441/3125),(222511/500000)), ((95619/250000),(22903/31250)), ((146427/200000),1), ((129379/1000000),(65739/125000)), ((62643/500000),(122619/250000)), ((91513/125000),1)]

def box0 : Box := [((31/251),(450667/1000000)), ((133517/1000000),(31657/55000)), ((267687/500000),(876219/1000000)), ((548971/1000000),(220/251)), ((267687/500000),(220/251)), ((549333/1000000),(220/251)), ((370523/1000000),(220/251)), ((8993/50000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((707831/1000000),1), ((31293/250000),(275191/500000)), ((31/251),(6361/12500)), ((141323/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(133517/1000000)⟩, ⟨1,0,false,(450667/1000000)⟩, ⟨1,5,true,(549333/1000000)⟩, ⟨2,12,false,(6361/12500)⟩, ⟨3,11,true,(31293/250000)⟩, ⟨4,2,false,(876219/1000000)⟩, ⟨4,10,true,(707831/1000000)⟩, ⟨5,3,true,(548971/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(450667/1000000)), ((133517/1000000),(31657/55000)), ((267687/500000),(876219/1000000)), ((548971/1000000),(220/251)), ((267687/500000),(87219/100000)), ((549333/1000000),(875783/1000000)), ((224247/500000),(220/251)), ((8993/50000),(724511/1000000)), ((34869/250000),(513769/1000000)), ((88279/250000),(739009/1000000)), ((707831/1000000),1), ((31293/250000),(109743/200000)), ((31/251),(6361/12500)), ((719777/1000000),1)]
def cutGroup1 : List Cut := [⟨6,4,false,(87219/100000)⟩, ⟨7,5,false,(875783/1000000)⟩, ⟨7,13,true,(719777/1000000)⟩, ⟨8,6,true,(224247/500000)⟩, ⟨9,11,false,(109743/200000)⟩, ⟨10,8,true,(34869/250000)⟩, ⟨11,7,false,(724511/1000000)⟩, ⟨12,9,false,(739009/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62609/500000),(450667/1000000)), ((133517/1000000),(31657/55000)), ((267687/500000),(876219/1000000)), ((548971/1000000),(875783/1000000)), ((267687/500000),(87219/100000)), ((549333/1000000),(875783/1000000)), ((314187/500000),(220/251)), ((211469/1000000),(724511/1000000)), ((34869/250000),(457883/1000000)), ((185149/500000),(739009/1000000)), ((707831/1000000),1), ((62609/500000),(109743/200000)), ((31/251),(6361/12500)), ((719777/1000000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(211469/1000000)⟩, ⟨14,8,false,(506377/1000000)⟩, ⟨14,9,true,(185149/500000)⟩, ⟨15,8,false,(457883/1000000)⟩, ⟨16,6,true,(314187/500000)⟩, ⟨17,3,false,(875783/1000000)⟩, ⟨18,0,true,(62609/500000)⟩, ⟨19,11,true,(62609/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125239/1000000),(450667/1000000)), ((149393/1000000),(35843/62500)), ((548971/1000000),(438047/500000)), ((548971/1000000),(87219/100000)), ((548971/1000000),(87219/100000)), ((549333/1000000),(875783/1000000)), ((314187/500000),(220/251)), ((211469/1000000),(724511/1000000)), ((34869/250000),(457883/1000000)), ((185149/500000),(739009/1000000)), ((707831/1000000),1), ((62609/500000),(109743/200000)), ((61953/500000),(6361/12500)), ((719777/1000000),1)]
def cutGroup3 : List Cut := [⟨20,2,false,(438047/500000)⟩, ⟨21,12,true,(61953/500000)⟩, ⟨22,3,false,(87219/100000)⟩, ⟨22,4,true,(548971/1000000)⟩, ⟨23,1,false,(35843/62500)⟩, ⟨24,2,true,(548971/1000000)⟩, ⟨25,0,true,(125239/1000000)⟩, ⟨0,1,true,(149393/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125239/1000000),(89991/200000)), ((149393/1000000),(35843/62500)), ((548971/1000000),(875037/1000000)), ((557667/1000000),(87219/100000)), ((548971/1000000),(861241/1000000)), ((551067/1000000),(875783/1000000)), ((314187/500000),(220/251)), ((211469/1000000),(724511/1000000)), ((34869/250000),(457883/1000000)), ((185149/500000),(739009/1000000)), ((721777/1000000),1), ((5119/40000),(109743/200000)), ((61953/500000),(62981/125000)), ((719777/1000000),1)]
def cutGroup4 : List Cut := [⟨1,0,false,(89991/200000)⟩, ⟨1,5,true,(551067/1000000)⟩, ⟨2,12,false,(62981/125000)⟩, ⟨3,11,true,(5119/40000)⟩, ⟨4,2,false,(875037/1000000)⟩, ⟨4,10,true,(721777/1000000)⟩, ⟨26,4,false,(861241/1000000)⟩, ⟨5,3,true,(557667/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125239/1000000),(89991/200000)), ((149393/1000000),(35843/62500)), ((548971/1000000),(875037/1000000)), ((557667/1000000),(87219/100000)), ((548971/1000000),(860053/1000000)), ((551067/1000000),(873667/1000000)), ((314187/500000),(220/251)), ((219647/1000000),(720843/1000000)), ((140193/1000000),(457883/1000000)), ((185149/500000),(2301/3125)), ((721777/1000000),1), ((5119/40000),(67291/125000)), ((61953/500000),(62981/125000)), ((180969/250000),1)]
def cutGroup5 : List Cut := [⟨6,4,false,(860053/1000000)⟩, ⟨7,5,false,(873667/1000000)⟩, ⟨7,13,true,(180969/250000)⟩, ⟨9,11,false,(67291/125000)⟩, ⟨10,8,true,(140193/1000000)⟩, ⟨11,7,false,(720843/1000000)⟩, ⟨12,9,false,(2301/3125)⟩, ⟨13,7,true,(219647/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64081/500000),(89991/200000)), ((149393/1000000),(35843/62500)), ((548971/1000000),(175001/200000)), ((557667/1000000),(87219/100000)), ((548971/1000000),(860053/1000000)), ((557667/1000000),(873667/1000000)), ((641971/1000000),(220/251)), ((289811/1000000),(720843/1000000)), ((140193/1000000),(454307/1000000)), ((187981/500000),(2301/3125)), ((721777/1000000),1), ((64081/500000),(67291/125000)), ((61953/500000),(62981/125000)), ((180969/250000),1)]
def cutGroup6 : List Cut := [⟨14,9,true,(187981/500000)⟩, ⟨27,7,true,(289811/1000000)⟩, ⟨15,8,false,(454307/1000000)⟩, ⟨16,6,true,(641971/1000000)⟩, ⟨17,5,true,(557667/1000000)⟩, ⟨18,0,true,(64081/500000)⟩, ⟨19,11,true,(64081/500000)⟩, ⟨20,2,false,(175001/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((64081/500000),(447839/1000000)), ((76987/500000),(567469/1000000)), ((557667/1000000),(175001/200000)), ((557667/1000000),(860053/1000000)), ((557667/1000000),(860053/1000000)), ((557667/1000000),(873667/1000000)), ((641971/1000000),(220/251)), ((289811/1000000),(720843/1000000)), ((140193/1000000),(454307/1000000)), ((187981/500000),(2301/3125)), ((721777/1000000),1), ((64081/500000),(67291/125000)), ((124747/1000000),(122619/250000)), ((180969/250000),1)]
def cutGroup7 : List Cut := [⟨21,12,true,(124747/1000000)⟩, ⟨22,3,false,(860053/1000000)⟩, ⟨22,4,true,(557667/1000000)⟩, ⟨23,1,false,(567469/1000000)⟩, ⟨24,2,true,(557667/1000000)⟩, ⟨0,1,true,(76987/500000)⟩, ⟨1,0,false,(447839/1000000)⟩, ⟨2,12,false,(122619/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((64081/500000),(447839/1000000)), ((76987/500000),(567469/1000000)), ((557667/1000000),(87279/100000)), ((282153/500000),(860053/1000000)), ((557667/1000000),(424737/500000)), ((557667/1000000),(217919/250000)), ((641971/1000000),(220/251)), ((289811/1000000),(720843/1000000)), ((140193/1000000),(454307/1000000)), ((187981/500000),(2301/3125)), ((146427/200000),1), ((128981/1000000),(65739/125000)), ((124747/1000000),(122619/250000)), ((91513/125000),1)]
def cutGroup8 : List Cut := [⟨3,11,true,(128981/1000000)⟩, ⟨4,2,false,(87279/100000)⟩, ⟨4,10,true,(146427/200000)⟩, ⟨26,4,false,(424737/500000)⟩, ⟨5,3,true,(282153/500000)⟩, ⟨7,5,false,(217919/250000)⟩, ⟨7,13,true,(91513/125000)⟩, ⟨9,11,false,(65739/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((64081/500000),(447839/1000000)), ((76987/500000),(567469/1000000)), ((557667/1000000),(87279/100000)), ((282153/500000),(860053/1000000)), ((557667/1000000),(424737/500000)), ((282153/500000),(217919/250000)), ((650667/1000000),(220/251)), ((312213/1000000),(712319/1000000)), ((441/3125),(222511/500000)), ((95619/250000),(22903/31250)), ((146427/200000),1), ((128981/1000000),(65739/125000)), ((124747/1000000),(122619/250000)), ((91513/125000),1)]
def cutGroup9 : List Cut := [⟨10,8,true,(441/3125)⟩, ⟨11,7,false,(712319/1000000)⟩, ⟨12,9,false,(22903/31250)⟩, ⟨14,9,true,(95619/250000)⟩, ⟨27,7,true,(312213/1000000)⟩, ⟨15,8,false,(222511/500000)⟩, ⟨16,6,true,(650667/1000000)⟩, ⟨17,5,true,(282153/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,0,true,(129379/1000000)⟩, ⟨19,11,true,(129379/1000000)⟩, ⟨20,2,false,(872721/1000000)⟩, ⟨21,12,true,(62643/500000)⟩, ⟨22,3,false,(424737/500000)⟩, ⟨22,4,true,(282153/500000)⟩, ⟨23,1,false,(281041/500000)⟩, ⟨24,2,true,(282153/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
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
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  exact coordinate_bounds p hbox hs hstate72


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) true, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,9,4) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-173030400267/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6155376957/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2209630491/40000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-9543366453/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-56369588619/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-43604878459/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3403353543/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-29821/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((849122419/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-49501421/488281250))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨129, false, (130418576141/250000000000)⟩, ⟨125, false, (1587099041/1953125000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨59, false, (157623320187/250000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨45, false, (312594542169/500000000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨12, false, (208615891177/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (4929953523/31250000000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (12635829807/125000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (48190851199/125000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (21098251001/100000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨34, true, (187405457831/500000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (112334328109/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (84569912527/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((84569912527/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (214786819547/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((214786819547/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (217847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((217847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (130418576141/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((130418576141/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1587099041/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1587099041/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (217064367313/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((217064367313/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (76809148801/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((76809148801/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (305278444539/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((305278444539/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (157623320187/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((157623320187/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (315281000889/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((315281000889/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (408065367939/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((408065367939/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (742297/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((742297/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (312594542169/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((312594542169/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (515974946633/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((515974946633/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (159670859767/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((159670859767/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (276408843663/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((276408843663/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (208615891177/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((208615891177/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (67359080407/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((67359080407/100000000000))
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
    floor_seed hs (5,1,6) true (4929953523/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-4929953523/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (12635829807/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-12635829807/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (35213180453/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-35213180453/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (282153/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-282153/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (48190851199/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-48190851199/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (21098251001/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-21098251001/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (282153/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-282153/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (187405457831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-187405457831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (112334328109/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-112334328109/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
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
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(-1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [64, 57, 46], ⟨24, true, (149167/500000)⟩⟩, ⟨.polynomial 1, [3, 37, 32], ⟨346, false, (124847/500000)⟩⟩, ⟨.polynomial 2, [3, 41, 30], ⟨136, false, (168287/250000)⟩⟩, ⟨.polynomial 3, [64, 55, 63, 59, 11], ⟨37, true, (12439/100000)⟩⟩, ⟨.polynomial 4, [70, 51, 69, 55, 22], ⟨123, true, (108657/1000000)⟩⟩, ⟨.polynomial 5, [71, 40, 66, 54, 18], ⟨235, true, (118473/1000000)⟩⟩, ⟨.polynomial 6, [68, 42, 67, 45, 8], ⟨36, true, (25057/125000)⟩⟩, ⟨.polynomial 7, [2, 45, 56, 47, 7], ⟨234, true, (110333/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (110333/1000000)⟩, ⟨36, true, (25057/125000)⟩, ⟨235, true, (118473/1000000)⟩, ⟨123, true, (108657/1000000)⟩, ⟨37, true, (12439/100000)⟩, ⟨136, false, (168287/250000)⟩, ⟨346, false, (124847/500000)⟩, ⟨24, true, (149167/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [3, 46, 57, 48, 15], ⟨138, true, (6113/50000)⟩⟩, ⟨.polynomial 8, [50, 0, 47, 46, 10], ⟨358, true, (100787/1000000)⟩⟩, ⟨.polynomial 9, [68, 56, 67, 57, 28], ⟨146, true, (67169/500000)⟩⟩, ⟨.polynomial 10, [72, 42, 70, 47, 13], ⟨56, true, (165487/1000000)⟩⟩, ⟨.polynomial 11, [73, 41, 67, 53, 24], ⟨359, true, (208451/1000000)⟩⟩, ⟨.polynomial 12, [74, 37, 69, 50, 22], ⟨357, true, (20807/125000)⟩⟩, ⟨.polynomial 13, [54, 35, 47, 3, 11], ⟨147, true, (2861/25000)⟩⟩, ⟨.polynomial 14, [52, 36, 48, 40, 12], ⟨157, true, (49879/500000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (49879/500000)⟩, ⟨147, true, (2861/25000)⟩, ⟨357, true, (20807/125000)⟩, ⟨359, true, (208451/1000000)⟩, ⟨56, true, (165487/1000000)⟩, ⟨146, true, (67169/500000)⟩, ⟨358, true, (100787/1000000)⟩, ⟨138, true, (6113/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [50, 72, 37, 77, 49, 4, 25], ⟨367, true, (9299/62500)⟩⟩, ⟨.polynomial 16, [65, 71, 49, 80, 64, 73, 21], ⟨47, true, (63739/500000)⟩⟩, ⟨.polynomial 17, [17, 54, 64, 79, 75, 12, 20], ⟨26, true, (209421/1000000)⟩⟩, ⟨.polynomial 18, [65, 5, 46, 13, 64, 55, 21], ⟨267, true, (30093/250000)⟩⟩, ⟨.polynomial 19, [14, 9, 56, 67, 70, 52, 21], ⟨256, true, (54447/500000)⟩⟩, ⟨.polynomial 20, [20, 5, 68, 77, 86, 51, 32], ⟨257, true, (139707/1000000)⟩⟩, ⟨.polynomial 21, [88, 44, 16, 74, 83, 64, 39], ⟨379, true, (104561/1000000)⟩⟩, ⟨.polynomial 22, [4, 80, 69], ⟨24, true, (395421/1000000)⟩⟩]
def state2 : List Endpoint := [⟨24, true, (395421/1000000)⟩, ⟨379, true, (104561/1000000)⟩, ⟨257, true, (139707/1000000)⟩, ⟨256, true, (54447/500000)⟩, ⟨267, true, (30093/250000)⟩, ⟨26, true, (209421/1000000)⟩, ⟨47, true, (63739/500000)⟩, ⟨367, true, (9299/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [17, 81, 63], ⟨34, true, (48307/125000)⟩⟩, ⟨.polynomial 24, [21, 77, 2], ⟨39, true, (321951/1000000)⟩⟩, ⟨.polynomial 25, [8, 80, 11], ⟨14, true, (167459/500000)⟩⟩, ⟨.polynomial 26, [83, 81, 11], ⟨15, true, (142879/500000)⟩⟩, ⟨.polynomial 27, [74, 7, 59], ⟨245, true, (147447/500000)⟩⟩, ⟨.polynomial 28, [72, 9, 50], ⟨126, true, (76593/250000)⟩⟩, ⟨.polynomial 29, [63, 13, 51], ⟨136, true, (5231/15625)⟩⟩, ⟨.polynomial 30, [23], ⟨123, true, (110333/1000000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (110333/1000000)⟩, ⟨136, true, (5231/15625)⟩, ⟨126, true, (76593/250000)⟩, ⟨245, true, (147447/500000)⟩, ⟨15, true, (142879/500000)⟩, ⟨14, true, (167459/500000)⟩, ⟨39, true, (321951/1000000)⟩, ⟨34, true, (48307/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [4], ⟨13, true, (142879/500000)⟩⟩, ⟨.polynomial 32, [73], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 33, [75], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [53, 81, 92, 16, 51, 46], ⟨16, false, (594931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [54, 82, 93, 17, 101, 41], ⟨126, false, (38479/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 83, 94, 18, 4, 5, 38], ⟨136, false, (567223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [56, 84, 95, 19, 11, 85], ⟨146, true, (71029/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [54, 81, 91, 102, 98, 10, 68], ⟨457, true, (36703/250000)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (36703/250000)⟩, ⟨146, true, (71029/500000)⟩, ⟨136, false, (567223/1000000)⟩, ⟨126, false, (38479/62500)⟩, ⟨16, false, (594931/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (142879/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [54, 79, 97, 33, 12, 77, 72], ⟨156, true, (10353/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [55, 80, 98, 34, 96, 28, 70], ⟨569, true, (25623/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 27, 96, 24, 97, 71, 65], ⟨579, true, (4867/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [52, 27, 97, 99, 109, 37, 11], ⟨237, true, (99313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [53, 28, 98, 100, 20, 15, 91], ⟨247, true, (369661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 29, 99, 101, 26, 24, 15], ⟨267, true, (153923/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [55, 30, 100, 102, 21, 87, 86], ⟨347, true, (357207/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 31, 101, 103, 104, 78, 8], ⟨467, true, (20047/200000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (20047/200000)⟩, ⟨347, true, (357207/1000000)⟩, ⟨267, true, (153923/1000000)⟩, ⟨247, true, (369661/1000000)⟩, ⟨237, true, (99313/1000000)⟩, ⟨579, true, (4867/40000)⟩, ⟨569, true, (25623/200000)⟩, ⟨156, true, (10353/50000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨467, true, (20047/200000)⟩, ⟨347, true, (357207/1000000)⟩, ⟨267, true, (153923/1000000)⟩, ⟨247, true, (369661/1000000)⟩, ⟨237, true, (99313/1000000)⟩, ⟨579, true, (4867/40000)⟩, ⟨569, true, (25623/200000)⟩, ⟨156, true, (10353/50000)⟩, ⟨457, true, (36703/250000)⟩, ⟨146, true, (71029/500000)⟩, ⟨136, false, (567223/1000000)⟩, ⟨126, false, (38479/62500)⟩, ⟨16, false, (594931/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (142879/500000)⟩, ⟨136, true, (5231/15625)⟩, ⟨126, true, (76593/250000)⟩, ⟨245, true, (147447/500000)⟩, ⟨15, true, (142879/500000)⟩, ⟨14, true, (167459/500000)⟩, ⟨39, true, (321951/1000000)⟩, ⟨24, true, (395421/1000000)⟩, ⟨257, true, (139707/1000000)⟩, ⟨256, true, (54447/500000)⟩, ⟨47, true, (63739/500000)⟩, ⟨367, true, (9299/62500)⟩, ⟨358, true, (100787/1000000)⟩, ⟨138, true, (6113/50000)⟩, ⟨234, true, (110333/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨129, false, (130418576141/250000000000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨59, false, (157623320187/250000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (48190851199/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 30, 31, 38, 39, 40, 46, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 66, 67, 68, 69, 71, 74, 77, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 100, 101, 102, 103, 104, 105, 109, 113, 114] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [38, 5, 67, 71, 73, 21], ⟨37, true, (65363/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [13, 49, 69, 70, 71, 50, 7], ⟨579, true, (31891/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [37, 11, 19, 66, 68, 59, 30], ⟨368, true, (48067/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [14, 51, 5, 65, 68, 12], ⟨147, true, (126291/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [38, 51, 65, 66, 28, 11, 10], ⟨567, true, (6491/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [38, 57, 60, 63, 20, 25, 24], ⟨16, true, (296251/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, true⟩, [39, 58, 61, 64, 5, 31, 77], ⟨67, true, (27103/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [40, 59, 62, 65, 11, 10, 30], ⟨267, true, (165641/1000000)⟩⟩]
def state6 : List Endpoint := [⟨267, true, (165641/1000000)⟩, ⟨67, true, (27103/250000)⟩, ⟨16, true, (296251/1000000)⟩, ⟨567, true, (6491/50000)⟩, ⟨147, true, (126291/1000000)⟩, ⟨368, true, (48067/500000)⟩, ⟨579, true, (31891/250000)⟩, ⟨37, true, (65363/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [40, 17, 24, 66, 83, 30, 82], ⟨26, true, (52711/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [41, 5, 63, 10, 84, 31, 83], ⟨27, true, (15717/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [20, 58, 36, 64, 25, 4], ⟨17, true, (1491/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [21, 59, 37, 65, 70, 20], ⟨147, true, (137077/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [22, 60, 38, 66, 68, 19], ⟨157, true, (12647/100000)⟩⟩, ⟨.polynomial 34, [13, 61], ⟨124, true, (140017/200000)⟩⟩, ⟨.polynomial 35, [14, 62], ⟨134, true, (140017/200000)⟩⟩, ⟨.polynomial 0, [6, 87, 79], ⟨24, true, (99211/250000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (99211/250000)⟩, ⟨134, true, (140017/200000)⟩, ⟨124, true, (140017/200000)⟩, ⟨157, true, (12647/100000)⟩, ⟨147, true, (137077/1000000)⟩, ⟨17, true, (1491/15625)⟩, ⟨27, true, (15717/125000)⟩, ⟨26, true, (52711/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [41, 5, 4], ⟨14, true, (359979/1000000)⟩⟩, ⟨.polynomial 37, [88, 6, 4], ⟨15, true, (157447/500000)⟩⟩, ⟨.polynomial 38, [89, 85, 16], ⟨59, true, (78391/250000)⟩⟩, ⟨.polynomial 39, [8, 12, 67], ⟨16, true, (74209/250000)⟩⟩, ⟨.polynomial 40, [95, 5, 35, 49, 63], ⟨123, true, (30261/250000)⟩⟩, ⟨.polynomial 5, [96, 48, 94, 87, 63], ⟨235, true, (119877/1000000)⟩⟩, ⟨.polynomial 7, [1, 79, 88, 7, 53], ⟨234, true, (14109/125000)⟩⟩, ⟨.polynomial 7, [2, 80, 89, 8, 60], ⟨138, true, (62537/500000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (62537/500000)⟩, ⟨234, true, (14109/125000)⟩, ⟨235, true, (119877/1000000)⟩, ⟨123, true, (30261/250000)⟩, ⟨16, true, (74209/250000)⟩, ⟨59, true, (78391/250000)⟩, ⟨15, true, (157447/500000)⟩, ⟨14, true, (359979/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨138, true, (62537/500000)⟩, ⟨234, true, (14109/125000)⟩, ⟨235, true, (119877/1000000)⟩, ⟨123, true, (30261/250000)⟩, ⟨16, true, (74209/250000)⟩, ⟨59, true, (78391/250000)⟩, ⟨15, true, (157447/500000)⟩, ⟨14, true, (359979/1000000)⟩, ⟨24, true, (99211/250000)⟩, ⟨134, true, (140017/200000)⟩, ⟨124, true, (140017/200000)⟩, ⟨157, true, (12647/100000)⟩, ⟨147, true, (137077/1000000)⟩, ⟨27, true, (15717/125000)⟩, ⟨267, true, (165641/1000000)⟩, ⟨567, true, (6491/50000)⟩, ⟨368, true, (48067/500000)⟩, ⟨247, true, (369661/1000000)⟩, ⟨156, true, (10353/50000)⟩, ⟨457, true, (36703/250000)⟩, ⟨136, false, (567223/1000000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (142879/500000)⟩, ⟨136, true, (5231/15625)⟩, ⟨245, true, (147447/500000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨129, false, (130418576141/250000000000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨125, true, (48190851199/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 21, 27, 31, 32, 34, 36, 37, 38, 39, 40, 42, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 87, 88, 90, 91, 95, 96, 97, 98, 99] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [52, 16, 51, 0, 20], ⟨358, true, (58073/500000)⟩⟩, ⟨.polynomial 9, [8, 58, 62, 11, 42], ⟨146, true, (73179/500000)⟩⟩, ⟨.polynomial 42, [3, 0, 59, 11, 34], ⟨346, true, (94013/1000000)⟩⟩, ⟨.polynomial 43, [65, 52, 9, 57, 25], ⟨45, true, (232093/1000000)⟩⟩, ⟨.polynomial 44, [66, 22, 10, 55, 26], ⟨56, true, (202677/1000000)⟩⟩, ⟨.polynomial 45, [31, 50, 61, 52, 28], ⟨259, true, (103397/500000)⟩⟩, ⟨.polynomial 46, [30, 50, 10, 56, 26], ⟨17, true, (597/6250)⟩⟩, ⟨.polynomial 47, [10, 19, 17, 57, 36], ⟨127, true, (47547/500000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (47547/500000)⟩, ⟨17, true, (597/6250)⟩, ⟨259, true, (103397/500000)⟩, ⟨56, true, (202677/1000000)⟩, ⟨45, true, (232093/1000000)⟩, ⟨346, true, (94013/1000000)⟩, ⟨146, true, (73179/500000)⟩, ⟨358, true, (58073/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [17, 52, 58, 6, 28], ⟨147, true, (138779/1000000)⟩⟩, ⟨.polynomial 15, [34, 69, 53, 71, 59, 4, 44], ⟨367, true, (2539/15625)⟩⟩, ⟨.polynomial 48, [34, 67, 35, 18, 14, 11, 42], ⟨36, true, (222211/1000000)⟩⟩, ⟨.polynomial 49, [7, 66, 58, 24, 16, 28, 47], ⟨257, true, (91401/500000)⟩⟩, ⟨.polynomial 17, [20, 63, 69, 74, 73, 14, 42], ⟨26, true, (230747/1000000)⟩⟩, ⟨.polynomial 50, [9, 63, 32, 37, 73, 22, 35], ⟨47, true, (89213/500000)⟩⟩, ⟨.polynomial 51, [9, 64, 29, 38, 74, 39, 36], ⟨67, true, (60389/500000)⟩⟩, ⟨.polynomial 52, [16, 33, 25, 66, 18, 63, 44], ⟨256, true, (116087/1000000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (116087/1000000)⟩, ⟨67, true, (60389/500000)⟩, ⟨47, true, (89213/500000)⟩, ⟨26, true, (230747/1000000)⟩, ⟨257, true, (91401/500000)⟩, ⟨36, true, (222211/1000000)⟩, ⟨367, true, (2539/15625)⟩, ⟨147, true, (138779/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [3, 77, 73], ⟨24, true, (416747/1000000)⟩⟩, ⟨.polynomial 23, [6, 78, 14], ⟨34, true, (51153/125000)⟩⟩, ⟨.polynomial 25, [4, 11, 9], ⟨14, true, (16509/40000)⟩⟩, ⟨.polynomial 26, [79, 12, 30], ⟨15, true, (31499/100000)⟩⟩, ⟨.polynomial 27, [77, 4, 68], ⟨245, true, (302087/1000000)⟩⟩, ⟨.polynomial 28, [13, 35, 65], ⟨126, true, (70747/200000)⟩⟩, ⟨.polynomial 53, [19, 73, 70], ⟨345, true, (280013/1000000)⟩⟩, ⟨.polynomial 29, [73, 13, 67], ⟨136, true, (21781/62500)⟩⟩]
def state11 : List Endpoint := [⟨136, true, (21781/62500)⟩, ⟨345, true, (280013/1000000)⟩, ⟨126, true, (70747/200000)⟩, ⟨245, true, (302087/1000000)⟩, ⟨15, true, (31499/100000)⟩, ⟨14, true, (16509/40000)⟩, ⟨34, true, (51153/125000)⟩, ⟨24, true, (416747/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [4], ⟨13, true, (31499/100000)⟩⟩, ⟨.polynomial 32, [34], ⟨145, false, (59983/200000)⟩⟩, ⟨.polynomial 33, [3], ⟨135, false, (719987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [68, 84, 88, 14, 2, 30, 56], ⟨136, false, (140427/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [69, 85, 89, 15, 9, 38], ⟨146, true, (153641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [70, 86, 90, 16, 34, 23, 76], ⟨569, true, (139163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [70, 85, 89, 43, 26, 9, 77], ⟨457, true, (151573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 28, 92, 20, 11, 83, 80], ⟨156, true, (105343/500000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (105343/500000)⟩, ⟨457, true, (151573/1000000)⟩, ⟨569, true, (139163/1000000)⟩, ⟨146, true, (153641/1000000)⟩, ⟨136, false, (140427/250000)⟩, ⟨135, false, (719987/1000000)⟩, ⟨145, false, (59983/200000)⟩, ⟨13, true, (31499/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [69, 23, 25, 18, 96, 33, 35], ⟨237, true, (51149/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [68, 44, 26, 93, 16, 12, 43], ⟨247, true, (383783/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 45, 27, 94, 16, 11, 43], ⟨347, true, (367883/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [70, 46, 28, 95, 96, 83, 6], ⟨467, true, (101943/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [57, 80, 21, 29, 41, 81, 6], ⟨579, true, (13489/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [70, 85, 21, 94, 95, 90, 36], ⟨368, true, (96503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [70, 9, 16, 95, 39, 47], ⟨346, true, (94959/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [70, 82, 94, 31, 23, 7, 9], ⟨567, true, (137157/1000000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (137157/1000000)⟩, ⟨346, true, (94959/1000000)⟩, ⟨368, true, (96503/1000000)⟩, ⟨579, true, (13489/100000)⟩, ⟨467, true, (101943/1000000)⟩, ⟨347, true, (367883/1000000)⟩, ⟨247, true, (383783/1000000)⟩, ⟨237, true, (51149/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨567, true, (137157/1000000)⟩, ⟨346, true, (94959/1000000)⟩, ⟨368, true, (96503/1000000)⟩, ⟨579, true, (13489/100000)⟩, ⟨467, true, (101943/1000000)⟩, ⟨347, true, (367883/1000000)⟩, ⟨247, true, (383783/1000000)⟩, ⟨237, true, (51149/500000)⟩, ⟨156, true, (105343/500000)⟩, ⟨457, true, (151573/1000000)⟩, ⟨146, true, (153641/1000000)⟩, ⟨136, false, (140427/250000)⟩, ⟨135, false, (719987/1000000)⟩, ⟨145, false, (59983/200000)⟩, ⟨13, true, (31499/100000)⟩, ⟨136, true, (21781/62500)⟩, ⟨245, true, (302087/1000000)⟩, ⟨15, true, (31499/100000)⟩, ⟨14, true, (16509/40000)⟩, ⟨24, true, (416747/1000000)⟩, ⟨47, true, (89213/500000)⟩, ⟨257, true, (91401/500000)⟩, ⟨367, true, (2539/15625)⟩, ⟨147, true, (138779/1000000)⟩, ⟨358, true, (58073/500000)⟩, ⟨234, true, (14109/125000)⟩, ⟨123, true, (30261/250000)⟩, ⟨134, true, (140017/200000)⟩, ⟨124, true, (140017/200000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨129, false, (130418576141/250000000000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 26, 28, 30, 31, 39, 41, 43, 49, 50, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [33, 51, 54, 1, 14, 18, 17], ⟨16, true, (335851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [34, 52, 55, 2, 8, 7, 22], ⟨267, true, (179927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [34, 25, 55, 7, 67, 21, 66], ⟨27, true, (32011/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [35, 26, 56, 8, 29, 31], ⟨127, true, (47667/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [15, 51, 26, 57, 18, 3], ⟨17, true, (107757/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [16, 52, 27, 58, 17, 59], ⟨357, false, (233089/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 53, 28, 59, 33, 16], ⟨147, true, (35337/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 54, 29, 60, 62, 15], ⟨157, true, (16039/125000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (16039/125000)⟩, ⟨147, true, (35337/250000)⟩, ⟨357, false, (233089/500000)⟩, ⟨17, true, (107757/1000000)⟩, ⟨127, true, (47667/500000)⟩, ⟨27, true, (32011/250000)⟩, ⟨267, true, (179927/1000000)⟩, ⟨16, true, (335851/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [12, 55], ⟨124, true, (701793/1000000)⟩⟩, ⟨.polynomial 35, [13, 56], ⟨134, true, (701793/1000000)⟩⟩, ⟨.polynomial 36, [30, 5, 3], ⟨14, true, (427531/1000000)⟩⟩, ⟨.polynomial 37, [72, 6, 3], ⟨15, true, (329069/1000000)⟩⟩, ⟨.polynomial 38, [73, 72, 15], ⟨59, true, (32089/100000)⟩⟩, ⟨.polynomial 54, [34, 9, 5], ⟨125, true, (25403/62500)⟩⟩, ⟨.polynomial 1, [15, 68, 65], ⟨345, true, (280959/1000000)⟩⟩, ⟨.polynomial 40, [80, 5, 29, 40, 57], ⟨123, true, (25257/200000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (25257/200000)⟩, ⟨345, true, (280959/1000000)⟩, ⟨125, true, (25403/62500)⟩, ⟨59, true, (32089/100000)⟩, ⟨15, true, (329069/1000000)⟩, ⟨14, true, (427531/1000000)⟩, ⟨134, true, (701793/1000000)⟩, ⟨124, true, (701793/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 5, [81, 40, 79, 75, 57], ⟨235, true, (24529/200000)⟩⟩, ⟨.polynomial 7, [1, 73, 76, 7, 48], ⟨234, true, (113827/1000000)⟩⟩, ⟨.polynomial 7, [2, 74, 77, 8, 55], ⟨138, true, (31533/250000)⟩⟩, ⟨.polynomial 41, [74, 21, 73, 0, 30], ⟨358, true, (14729/125000)⟩⟩, ⟨.polynomial 9, [9, 78, 82, 11, 64], ⟨146, true, (155921/1000000)⟩⟩, ⟨.polynomial 42, [3, 0, 79, 11, 56], ⟨346, true, (9561/100000)⟩⟩, ⟨.polynomial 55, [85, 31, 83, 7, 16], ⟨45, true, (29941/125000)⟩⟩, ⟨.polynomial 44, [86, 31, 11, 77, 35], ⟨56, true, (41527/200000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (41527/200000)⟩, ⟨45, true, (29941/125000)⟩, ⟨346, true, (9561/100000)⟩, ⟨146, true, (155921/1000000)⟩, ⟨358, true, (14729/125000)⟩, ⟨138, true, (31533/250000)⟩, ⟨234, true, (113827/1000000)⟩, ⟨235, true, (24529/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [40, 72, 10, 74, 37], ⟨259, true, (54927/250000)⟩⟩, ⟨.polynomial 47, [9, 18, 16, 78, 57], ⟨127, true, (96743/1000000)⟩⟩, ⟨.polynomial 13, [16, 73, 79, 5, 37], ⟨147, true, (17751/125000)⟩⟩, ⟨.polynomial 15, [42, 88, 74, 90, 80, 3, 65], ⟨367, true, (661/4000)⟩⟩, ⟨.polynomial 48, [42, 86, 43, 47, 27, 10, 63], ⟨36, true, (245039/1000000)⟩⟩, ⟨.polynomial 49, [6, 86, 79, 26, 16, 35, 68], ⟨257, true, (192783/1000000)⟩⟩, ⟨.polynomial 17, [49, 84, 88, 93, 92, 13, 63], ⟨26, true, (235587/1000000)⟩⟩, ⟨.polynomial 50, [8, 84, 40, 45, 92, 21, 43], ⟨47, true, (187901/1000000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (187901/1000000)⟩, ⟨26, true, (235587/1000000)⟩, ⟨257, true, (192783/1000000)⟩, ⟨36, true, (245039/1000000)⟩, ⟨367, true, (661/4000)⟩, ⟨147, true, (17751/125000)⟩, ⟨127, true, (96743/1000000)⟩, ⟨259, true, (54927/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨47, true, (187901/1000000)⟩, ⟨26, true, (235587/1000000)⟩, ⟨257, true, (192783/1000000)⟩, ⟨36, true, (245039/1000000)⟩, ⟨367, true, (661/4000)⟩, ⟨147, true, (17751/125000)⟩, ⟨127, true, (96743/1000000)⟩, ⟨259, true, (54927/250000)⟩, ⟨56, true, (41527/200000)⟩, ⟨45, true, (29941/125000)⟩, ⟨346, true, (9561/100000)⟩, ⟨358, true, (14729/125000)⟩, ⟨234, true, (113827/1000000)⟩, ⟨123, true, (25257/200000)⟩, ⟨59, true, (32089/100000)⟩, ⟨15, true, (329069/1000000)⟩, ⟨134, true, (701793/1000000)⟩, ⟨124, true, (701793/1000000)⟩, ⟨157, true, (16039/125000)⟩, ⟨17, true, (107757/1000000)⟩, ⟨27, true, (32011/250000)⟩, ⟨267, true, (179927/1000000)⟩, ⟨567, true, (137157/1000000)⟩, ⟨156, true, (105343/500000)⟩, ⟨135, false, (719987/1000000)⟩, ⟨13, true, (31499/100000)⟩, ⟨136, true, (21781/62500)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨129, false, (130418576141/250000000000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 19, 20, 22, 23, 24, 27, 29, 30, 32, 40, 44, 46, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [8, 51, 22, 25, 59, 26, 24], ⟨67, true, (412/3125)⟩⟩, ⟨.polynomial 52, [13, 24, 18, 53, 14, 50, 31], ⟨256, true, (2351/20000)⟩⟩, ⟨.polynomial 22, [3, 62, 58], ⟨24, true, (421587/1000000)⟩⟩, ⟨.polynomial 23, [6, 63, 13], ⟨34, true, (433649/1000000)⟩⟩, ⟨.polynomial 25, [4, 23, 9], ⟨14, true, (218833/500000)⟩⟩, ⟨.polynomial 27, [61, 3, 54], ⟨245, true, (6071/20000)⟩⟩, ⟨.polynomial 28, [12, 27, 51], ⟨126, true, (36967/100000)⟩⟩, ⟨.polynomial 53, [17, 59, 56], ⟨345, true, (28161/100000)⟩⟩]
def state18 : List Endpoint := [⟨345, true, (28161/100000)⟩, ⟨126, true, (36967/100000)⟩, ⟨245, true, (6071/20000)⟩, ⟨14, true, (218833/500000)⟩, ⟨34, true, (433649/1000000)⟩, ⟨24, true, (421587/1000000)⟩, ⟨256, true, (2351/20000)⟩, ⟨67, true, (412/3125)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [59, 12, 53], ⟨136, true, (281/800)⟩⟩, ⟨.polynomial 31, [24], ⟨13, true, (329069/1000000)⟩⟩, ⟨.polynomial 32, [26], ⟨145, false, (298207/1000000)⟩⟩, ⟨.polynomial 33, [3], ⟨135, false, (71839/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [54, 68, 72, 13, 2, 25, 42], ⟨136, false, (559041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [55, 69, 73, 14, 8, 30], ⟨146, true, (3933/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 70, 74, 15, 28, 21, 62], ⟨569, true, (141957/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [56, 70, 73, 35, 24, 9, 63], ⟨457, true, (15307/100000)⟩⟩]
def state19 : List Endpoint := [⟨457, true, (15307/100000)⟩, ⟨569, true, (141957/1000000)⟩, ⟨146, true, (3933/25000)⟩, ⟨136, false, (559041/1000000)⟩, ⟨135, false, (71839/100000)⟩, ⟨145, false, (298207/1000000)⟩, ⟨13, true, (329069/1000000)⟩, ⟨136, true, (281/800)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 26, 76, 19, 31, 69, 66], ⟨156, true, (212721/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [55, 22, 36, 17, 80, 29, 30], ⟨237, true, (1632/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [54, 36, 37, 77, 15, 12, 35], ⟨247, true, (77261/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [55, 37, 38, 78, 15, 11, 35], ⟨347, true, (374519/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 38, 39, 79, 80, 69, 6], ⟨467, true, (51243/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [48, 66, 20, 40, 35, 67, 6], ⟨579, true, (137491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [56, 71, 20, 78, 79, 76, 33], ⟨368, true, (48379/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [56, 9, 16, 79, 35, 39], ⟨346, true, (47897/500000)⟩⟩]
def state20 : List Endpoint := [⟨346, true, (47897/500000)⟩, ⟨368, true, (48379/500000)⟩, ⟨579, true, (137491/1000000)⟩, ⟨467, true, (51243/500000)⟩, ⟨347, true, (374519/1000000)⟩, ⟨247, true, (77261/200000)⟩, ⟨237, true, (1632/15625)⟩, ⟨156, true, (212721/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [56, 68, 79, 30, 22, 7, 9], ⟨567, true, (69521/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [56, 74, 77, 1, 15, 20, 40], ⟨16, true, (352249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [57, 75, 78, 2, 8, 7, 28], ⟨267, true, (5751/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [57, 32, 78, 7, 90, 24, 89], ⟨27, true, (16071/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [58, 33, 79, 8, 41, 45], ⟨127, true, (2421/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [16, 74, 33, 80, 19, 3], ⟨17, true, (113341/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [17, 75, 34, 81, 18, 82], ⟨357, false, (231951/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 76, 35, 82, 47, 17], ⟨147, true, (71459/500000)⟩⟩]
def state21 : List Endpoint := [⟨147, true, (71459/500000)⟩, ⟨357, false, (231951/500000)⟩, ⟨17, true, (113341/1000000)⟩, ⟨127, true, (2421/25000)⟩, ⟨27, true, (16071/125000)⟩, ⟨267, true, (5751/31250)⟩, ⟨16, true, (352249/1000000)⟩, ⟨567, true, (69521/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨147, true, (71459/500000)⟩, ⟨357, false, (231951/500000)⟩, ⟨17, true, (113341/1000000)⟩, ⟨127, true, (2421/25000)⟩, ⟨27, true, (16071/125000)⟩, ⟨267, true, (5751/31250)⟩, ⟨16, true, (352249/1000000)⟩, ⟨567, true, (69521/500000)⟩, ⟨346, true, (47897/500000)⟩, ⟨368, true, (48379/500000)⟩, ⟨579, true, (137491/1000000)⟩, ⟨467, true, (51243/500000)⟩, ⟨247, true, (77261/200000)⟩, ⟨156, true, (212721/1000000)⟩, ⟨457, true, (15307/100000)⟩, ⟨136, false, (559041/1000000)⟩, ⟨135, false, (71839/100000)⟩, ⟨145, false, (298207/1000000)⟩, ⟨13, true, (329069/1000000)⟩, ⟨136, true, (281/800)⟩, ⟨245, true, (6071/20000)⟩, ⟨24, true, (421587/1000000)⟩, ⟨47, true, (187901/1000000)⟩, ⟨257, true, (192783/1000000)⟩, ⟨36, true, (245039/1000000)⟩, ⟨367, true, (661/4000)⟩, ⟨358, true, (14729/125000)⟩, ⟨234, true, (113827/1000000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 19, 20, 21, 22, 23, 26, 29, 32, 34, 35, 36, 43, 44, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 44, 25, 50, 52, 13], ⟨157, true, (129263/1000000)⟩⟩, ⟨.polynomial 34, [12, 45], ⟨124, true, (10974/15625)⟩⟩, ⟨.polynomial 35, [13, 46], ⟨134, true, (10974/15625)⟩⟩, ⟨.polynomial 36, [25, 5, 3], ⟨14, true, (1388/3125)⟩⟩, ⟨.polynomial 37, [62, 6, 3], ⟨15, true, (83901/250000)⟩⟩, ⟨.polynomial 38, [63, 62, 15], ⟨59, true, (323491/1000000)⟩⟩, ⟨.polynomial 54, [29, 9, 5], ⟨125, true, (209443/500000)⟩⟩, ⟨.polynomial 1, [15, 58, 55], ⟨345, true, (140897/500000)⟩⟩]
def state22 : List Endpoint := [⟨345, true, (140897/500000)⟩, ⟨125, true, (209443/500000)⟩, ⟨59, true, (323491/1000000)⟩, ⟨15, true, (83901/250000)⟩, ⟨14, true, (1388/3125)⟩, ⟨134, true, (10974/15625)⟩, ⟨124, true, (10974/15625)⟩, ⟨157, true, (129263/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [70, 5, 26, 35, 48], ⟨123, true, (32183/250000)⟩⟩, ⟨.polynomial 5, [71, 35, 69, 65, 48], ⟨235, true, (122949/1000000)⟩⟩, ⟨.polynomial 7, [1, 63, 66, 7, 40], ⟨234, true, (57119/500000)⟩⟩, ⟨.polynomial 7, [2, 64, 67, 8, 46], ⟨138, true, (31647/250000)⟩⟩, ⟨.polynomial 41, [64, 21, 63, 0, 27], ⟨358, true, (118727/1000000)⟩⟩, ⟨.polynomial 9, [9, 68, 72, 11, 55], ⟨146, true, (39573/250000)⟩⟩, ⟨.polynomial 42, [3, 0, 69, 11, 47], ⟨346, true, (48027/500000)⟩⟩, ⟨.polynomial 55, [75, 29, 73, 7, 16], ⟨45, true, (242691/1000000)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (242691/1000000)⟩, ⟨346, true, (48027/500000)⟩, ⟨146, true, (39573/250000)⟩, ⟨358, true, (118727/1000000)⟩, ⟨138, true, (31647/250000)⟩, ⟨234, true, (57119/500000)⟩, ⟨235, true, (122949/1000000)⟩, ⟨123, true, (32183/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [76, 29, 11, 67, 32], ⟨56, true, (210541/1000000)⟩⟩, ⟨.polynomial 45, [37, 62, 10, 64, 34], ⟨259, true, (225301/1000000)⟩⟩, ⟨.polynomial 47, [9, 18, 16, 68, 49], ⟨127, true, (609/6250)⟩⟩, ⟨.polynomial 13, [16, 63, 69, 5, 34], ⟨147, true, (14317/100000)⟩⟩, ⟨.polynomial 15, [39, 78, 64, 80, 70, 3, 56], ⟨367, true, (33217/200000)⟩⟩, ⟨.polynomial 56, [13, 27, 70, 45, 73, 80, 52], ⟨56, true, (27099/125000)⟩⟩, ⟨.polynomial 48, [40, 77, 41, 43, 28, 11, 55], ⟨36, true, (15759/62500)⟩⟩, ⟨.polynomial 49, [7, 77, 70, 27, 17, 35, 60], ⟨257, true, (97713/500000)⟩⟩]
def state24 : List Endpoint := [⟨257, true, (97713/500000)⟩, ⟨36, true, (15759/62500)⟩, ⟨56, true, (27099/125000)⟩, ⟨367, true, (33217/200000)⟩, ⟨147, true, (14317/100000)⟩, ⟨127, true, (609/6250)⟩, ⟨259, true, (225301/1000000)⟩, ⟨56, true, (210541/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 17, [45, 75, 79, 84, 83, 14, 56], ⟨26, true, (47337/200000)⟩⟩, ⟨.polynomial 50, [9, 75, 39, 43, 83, 22, 41], ⟨47, true, (38491/200000)⟩⟩, ⟨.polynomial 51, [4, 76, 33, 44, 84, 45, 42], ⟨67, true, (68613/500000)⟩⟩, ⟨.polynomial 52, [16, 40, 25, 78, 18, 75, 58], ⟨256, true, (23649/200000)⟩⟩, ⟨.polynomial 22, [3, 87, 83], ⟨24, true, (84537/200000)⟩⟩, ⟨.polynomial 23, [6, 88, 14], ⟨34, true, (220599/500000)⟩⟩, ⟨.polynomial 25, [4, 32, 10], ⟨14, true, (224483/500000)⟩⟩, ⟨.polynomial 27, [86, 3, 79], ⟨245, true, (60849/200000)⟩⟩]
def state25 : List Endpoint := [⟨245, true, (60849/200000)⟩, ⟨14, true, (224483/500000)⟩, ⟨34, true, (220599/500000)⟩, ⟨24, true, (84537/200000)⟩, ⟨256, true, (23649/200000)⟩, ⟨67, true, (68613/500000)⟩, ⟨47, true, (38491/200000)⟩, ⟨26, true, (47337/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨245, true, (60849/200000)⟩, ⟨14, true, (224483/500000)⟩, ⟨34, true, (220599/500000)⟩, ⟨24, true, (84537/200000)⟩, ⟨256, true, (23649/200000)⟩, ⟨67, true, (68613/500000)⟩, ⟨47, true, (38491/200000)⟩, ⟨26, true, (47337/200000)⟩, ⟨257, true, (97713/500000)⟩, ⟨36, true, (15759/62500)⟩, ⟨56, true, (27099/125000)⟩, ⟨367, true, (33217/200000)⟩, ⟨147, true, (14317/100000)⟩, ⟨127, true, (609/6250)⟩, ⟨259, true, (225301/1000000)⟩, ⟨45, true, (242691/1000000)⟩, ⟨346, true, (48027/500000)⟩, ⟨358, true, (118727/1000000)⟩, ⟨234, true, (57119/500000)⟩, ⟨123, true, (32183/250000)⟩, ⟨59, true, (323491/1000000)⟩, ⟨15, true, (83901/250000)⟩, ⟨134, true, (10974/15625)⟩, ⟨124, true, (10974/15625)⟩, ⟨157, true, (129263/1000000)⟩, ⟨17, true, (113341/1000000)⟩, ⟨27, true, (16071/125000)⟩, ⟨267, true, (5751/31250)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 26, 27, 29, 30, 31, 34, 36, 37, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [13, 27, 44], ⟨126, true, (46809/125000)⟩⟩, ⟨.polynomial 53, [17, 52, 49], ⟨345, true, (141027/500000)⟩⟩, ⟨.polynomial 29, [52, 13, 46], ⟨136, true, (70417/200000)⟩⟩, ⟨.polynomial 31, [24], ⟨13, true, (83901/250000)⟩⟩, ⟨.polynomial 32, [26], ⟨145, false, (4651/15625)⟩⟩, ⟨.polynomial 33, [3], ⟨135, false, (358973/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [48, 61, 65, 13, 2, 25, 37], ⟨136, false, (557801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [49, 62, 66, 14, 8, 30], ⟨146, true, (31791/200000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (31791/200000)⟩, ⟨136, false, (557801/1000000)⟩, ⟨135, false, (358973/500000)⟩, ⟨145, false, (4651/15625)⟩, ⟨13, true, (83901/250000)⟩, ⟨136, true, (70417/200000)⟩, ⟨345, true, (141027/500000)⟩, ⟨126, true, (46809/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [50, 63, 67, 15, 28, 22, 55], ⟨569, true, (143089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [50, 63, 66, 35, 24, 9, 56], ⟨457, true, (153719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [51, 64, 67, 36, 20, 14, 1], ⟨567, true, (140601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [51, 27, 70, 20, 32, 63, 60], ⟨156, true, (53403/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [50, 24, 37, 18, 74, 30, 31], ⟨237, true, (105507/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 37, 38, 71, 16, 13, 36], ⟨247, true, (193619/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 38, 39, 72, 16, 12, 36], ⟨347, true, (47083/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 39, 40, 73, 74, 63, 7], ⟨467, true, (102727/1000000)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (102727/1000000)⟩, ⟨347, true, (47083/125000)⟩, ⟨247, true, (193619/500000)⟩, ⟨237, true, (105507/1000000)⟩, ⟨156, true, (53403/250000)⟩, ⟨567, true, (140601/1000000)⟩, ⟨457, true, (153719/1000000)⟩, ⟨569, true, (143089/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [44, 60, 21, 41, 36, 61, 7], ⟨579, true, (138573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [51, 65, 21, 72, 73, 70, 34], ⟨368, true, (96893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [51, 10, 17, 73, 36, 40], ⟨346, true, (96141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [51, 67, 70, 0, 15, 20, 40], ⟨16, true, (359801/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [52, 68, 71, 1, 7, 6, 28], ⟨267, true, (46371/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 33, 71, 6, 83, 24, 82], ⟨27, true, (128687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [53, 34, 72, 7, 41, 45], ⟨127, true, (97477/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [16, 67, 34, 73, 19, 3], ⟨17, true, (57971/500000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (57971/500000)⟩, ⟨127, true, (97477/1000000)⟩, ⟨27, true, (128687/1000000)⟩, ⟨267, true, (46371/250000)⟩, ⟨16, true, (359801/1000000)⟩, ⟨346, true, (96141/1000000)⟩, ⟨368, true, (96893/1000000)⟩, ⟨579, true, (138573/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [17, 68, 35, 74, 18, 75], ⟨357, false, (1447/3125)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 69, 36, 75, 47, 17], ⟨147, true, (143599/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 70, 37, 76, 78, 14], ⟨157, true, (129699/1000000)⟩⟩, ⟨.polynomial 34, [11, 71], ⟨124, true, (702577/1000000)⟩⟩, ⟨.polynomial 35, [12, 72], ⟨134, true, (702577/1000000)⟩⟩, ⟨.polynomial 36, [35, 5, 3], ⟨14, true, (112999/250000)⟩⟩, ⟨.polynomial 37, [88, 6, 3], ⟨15, true, (338641/1000000)⟩⟩, ⟨.polynomial 38, [89, 88, 14], ⟨59, true, (324573/1000000)⟩⟩]
def state29 : List Endpoint := [⟨59, true, (324573/1000000)⟩, ⟨15, true, (338641/1000000)⟩, ⟨14, true, (112999/250000)⟩, ⟨134, true, (702577/1000000)⟩, ⟨124, true, (702577/1000000)⟩, ⟨157, true, (129699/1000000)⟩, ⟨147, true, (143599/1000000)⟩, ⟨357, false, (1447/3125)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [40, 9, 5], ⟨125, true, (211301/500000)⟩⟩, ⟨.polynomial 1, [14, 84, 81], ⟨345, true, (282141/1000000)⟩⟩, ⟨.polynomial 40, [96, 5, 30, 52, 74], ⟨123, true, (25973/200000)⟩⟩, ⟨.polynomial 5, [97, 52, 95, 91, 74], ⟨235, true, (12311/100000)⟩⟩, ⟨.polynomial 7, [1, 89, 92, 7, 66], ⟨234, true, (114427/1000000)⟩⟩, ⟨.polynomial 7, [2, 90, 93, 8, 72], ⟨138, true, (126797/1000000)⟩⟩, ⟨.polynomial 41, [90, 20, 89, 0, 31], ⟨358, true, (119163/1000000)⟩⟩, ⟨.polynomial 9, [9, 94, 98, 11, 81], ⟨146, true, (159407/1000000)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (159407/1000000)⟩, ⟨358, true, (119163/1000000)⟩, ⟨138, true, (126797/1000000)⟩, ⟨234, true, (114427/1000000)⟩, ⟨235, true, (12311/100000)⟩, ⟨123, true, (25973/200000)⟩, ⟨345, true, (282141/1000000)⟩, ⟨125, true, (211301/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨146, true, (159407/1000000)⟩, ⟨358, true, (119163/1000000)⟩, ⟨234, true, (114427/1000000)⟩, ⟨235, true, (12311/100000)⟩, ⟨123, true, (25973/200000)⟩, ⟨345, true, (282141/1000000)⟩, ⟨125, true, (211301/500000)⟩, ⟨59, true, (324573/1000000)⟩, ⟨15, true, (338641/1000000)⟩, ⟨134, true, (702577/1000000)⟩, ⟨124, true, (702577/1000000)⟩, ⟨157, true, (129699/1000000)⟩, ⟨147, true, (143599/1000000)⟩, ⟨357, false, (1447/3125)⟩, ⟨17, true, (57971/500000)⟩, ⟨27, true, (128687/1000000)⟩, ⟨267, true, (46371/250000)⟩, ⟨16, true, (359801/1000000)⟩, ⟨247, true, (193619/500000)⟩, ⟨156, true, (53403/250000)⟩, ⟨567, true, (140601/1000000)⟩, ⟨457, true, (153719/1000000)⟩, ⟨136, false, (557801/1000000)⟩, ⟨135, false, (358973/500000)⟩, ⟨145, false, (4651/15625)⟩, ⟨13, true, (83901/250000)⟩, ⟨136, true, (70417/200000)⟩, ⟨245, true, (60849/200000)⟩, ⟨24, true, (84537/200000)⟩, ⟨36, true, (15759/62500)⟩, ⟨56, true, (27099/125000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 26, 28, 29, 30, 33, 34, 35, 36, 37, 40, 43, 49, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [2, 0, 58, 9, 36], ⟨346, true, (96261/1000000)⟩⟩, ⟨.polynomial 55, [64, 22, 62, 6, 14], ⟨45, true, (61001/250000)⟩⟩, ⟨.polynomial 45, [29, 50, 8, 52, 26], ⟨259, true, (22709/100000)⟩⟩, ⟨.polynomial 47, [7, 15, 13, 56, 37], ⟨127, true, (97757/1000000)⟩⟩, ⟨.polynomial 13, [13, 51, 57, 4, 26], ⟨147, true, (28743/200000)⟩⟩, ⟨.polynomial 15, [31, 66, 52, 68, 58, 35, 44], ⟨367, true, (16713/100000)⟩⟩, ⟨.polynomial 56, [11, 23, 58, 35, 61, 68, 40], ⟨56, true, (220579/1000000)⟩⟩, ⟨.polynomial 48, [32, 65, 33, 35, 24, 9, 43], ⟨36, true, (127383/500000)⟩⟩]
def state31 : List Endpoint := [⟨36, true, (127383/500000)⟩, ⟨56, true, (220579/1000000)⟩, ⟨367, true, (16713/100000)⟩, ⟨147, true, (28743/200000)⟩, ⟨127, true, (97757/1000000)⟩, ⟨259, true, (22709/100000)⟩, ⟨45, true, (61001/250000)⟩, ⟨346, true, (96261/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 49, [6, 65, 58, 23, 15, 26, 48], ⟨257, true, (24559/125000)⟩⟩, ⟨.polynomial 17, [37, 63, 67, 72, 71, 12, 44], ⟨26, true, (236953/1000000)⟩⟩, ⟨.polynomial 50, [8, 63, 31, 35, 71, 19, 33], ⟨47, true, (24309/125000)⟩⟩, ⟨.polynomial 51, [4, 64, 31, 36, 72, 37, 34], ⟨67, true, (2186/15625)⟩⟩, ⟨.polynomial 52, [14, 31, 22, 66, 16, 63, 46], ⟨256, true, (118559/1000000)⟩⟩, ⟨.polynomial 22, [3, 75, 71], ⟨24, true, (422953/1000000)⟩⟩, ⟨.polynomial 23, [6, 76, 13], ⟨34, true, (444027/1000000)⟩⟩, ⟨.polynomial 25, [4, 29, 10], ⟨14, true, (454129/1000000)⟩⟩]
def state32 : List Endpoint := [⟨14, true, (454129/1000000)⟩, ⟨34, true, (444027/1000000)⟩, ⟨24, true, (422953/1000000)⟩, ⟨256, true, (118559/1000000)⟩, ⟨67, true, (2186/15625)⟩, ⟨47, true, (24309/125000)⟩, ⟨26, true, (236953/1000000)⟩, ⟨257, true, (24559/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 27, [74, 3, 67], ⟨245, true, (304559/1000000)⟩⟩, ⟨.polynomial 28, [13, 33, 64], ⟨126, true, (376241/1000000)⟩⟩, ⟨.polynomial 53, [17, 72, 69], ⟨345, true, (282261/1000000)⟩⟩, ⟨.polynomial 29, [72, 13, 66], ⟨136, true, (35313/100000)⟩⟩, ⟨.polynomial 31, [28], ⟨13, true, (338641/1000000)⟩⟩, ⟨.polynomial 32, [30], ⟨145, false, (297423/1000000)⟩⟩, ⟨.polynomial 33, [3], ⟨135, false, (717739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [68, 81, 85, 13, 2, 27, 57], ⟨136, false, (22289/40000)⟩⟩]
def state33 : List Endpoint := [⟨136, false, (22289/40000)⟩, ⟨135, false, (717739/1000000)⟩, ⟨145, false, (297423/1000000)⟩, ⟨13, true, (338641/1000000)⟩, ⟨136, true, (35313/100000)⟩, ⟨345, true, (282261/1000000)⟩, ⟨126, true, (376241/1000000)⟩, ⟨245, true, (304559/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [69, 82, 86, 14, 8, 34], ⟨146, true, (159701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [70, 83, 87, 15, 32, 22, 75], ⟨569, true, (28697/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [70, 83, 86, 41, 24, 9, 76], ⟨457, true, (153993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [71, 84, 87, 42, 20, 14, 1], ⟨567, true, (35381/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [71, 27, 90, 20, 36, 83, 80], ⟨156, true, (53507/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [70, 24, 43, 18, 94, 31, 33], ⟨237, true, (26501/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 41, 44, 91, 16, 13, 40], ⟨247, true, (387613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 42, 45, 92, 16, 12, 40], ⟨347, true, (15101/40000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (15101/40000)⟩, ⟨247, true, (387613/1000000)⟩, ⟨237, true, (26501/250000)⟩, ⟨156, true, (53507/250000)⟩, ⟨567, true, (35381/250000)⟩, ⟨457, true, (153993/1000000)⟩, ⟨569, true, (28697/200000)⟩, ⟨146, true, (159701/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [71, 43, 46, 93, 94, 83, 7], ⟨467, true, (102837/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [64, 80, 21, 47, 40, 81, 7], ⟨579, true, (69519/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [71, 85, 21, 92, 93, 90, 35], ⟨368, true, (96959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [71, 10, 17, 93, 37, 44], ⟨346, true, (963/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [71, 87, 90, 0, 15, 20, 44], ⟨16, true, (90823/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [72, 88, 91, 1, 7, 6, 28], ⟨267, true, (18611/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [72, 33, 91, 6, 103, 24, 102], ⟨27, true, (32179/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [73, 34, 92, 7, 43, 49], ⟨127, true, (3911/40000)⟩⟩]
def state35 : List Endpoint := [⟨127, true, (3911/40000)⟩, ⟨27, true, (32179/250000)⟩, ⟨267, true, (18611/100000)⟩, ⟨16, true, (90823/250000)⟩, ⟨346, true, (963/10000)⟩, ⟨368, true, (96959/1000000)⟩, ⟨579, true, (69519/500000)⟩, ⟨467, true, (102837/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨127, true, (3911/40000)⟩, ⟨27, true, (32179/250000)⟩, ⟨267, true, (18611/100000)⟩, ⟨16, true, (90823/250000)⟩, ⟨346, true, (963/10000)⟩, ⟨368, true, (96959/1000000)⟩, ⟨579, true, (69519/500000)⟩, ⟨467, true, (102837/1000000)⟩, ⟨247, true, (387613/1000000)⟩, ⟨156, true, (53507/250000)⟩, ⟨567, true, (35381/250000)⟩, ⟨457, true, (153993/1000000)⟩, ⟨146, true, (159701/1000000)⟩, ⟨136, false, (22289/40000)⟩, ⟨135, false, (717739/1000000)⟩, ⟨145, false, (297423/1000000)⟩, ⟨13, true, (338641/1000000)⟩, ⟨136, true, (35313/100000)⟩, ⟨245, true, (304559/1000000)⟩, ⟨24, true, (422953/1000000)⟩, ⟨47, true, (24309/125000)⟩, ⟨257, true, (24559/125000)⟩, ⟨36, true, (127383/500000)⟩, ⟨56, true, (220579/1000000)⟩, ⟨367, true, (16713/100000)⟩, ⟨358, true, (119163/1000000)⟩, ⟨234, true, (114427/1000000)⟩, ⟨134, true, (702577/1000000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 26, 29, 31, 32, 33, 34, 41, 42, 49, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 44, 24, 50, 16, 3], ⟨17, true, (117151/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [14, 45, 25, 51, 15, 52], ⟨357, false, (462639/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 46, 26, 52, 29, 14], ⟨147, true, (17989/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 47, 27, 53, 55, 12], ⟨157, true, (64951/500000)⟩⟩, ⟨.polynomial 34, [11, 48], ⟨124, true, (702687/1000000)⟩⟩, ⟨.polynomial 35, [12, 49], ⟨134, true, (702687/1000000)⟩⟩, ⟨.polynomial 36, [26, 5, 3], ⟨14, true, (91107/200000)⟩⟩, ⟨.polynomial 37, [65, 6, 3], ⟨15, true, (340053/1000000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (340053/1000000)⟩, ⟨14, true, (91107/200000)⟩, ⟨134, true, (702687/1000000)⟩, ⟨124, true, (702687/1000000)⟩, ⟨157, true, (64951/500000)⟩, ⟨147, true, (17989/125000)⟩, ⟨357, false, (462639/1000000)⟩, ⟨17, true, (117151/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 38, [66, 65, 14], ⟨59, true, (162519/500000)⟩⟩, ⟨.polynomial 54, [30, 9, 5], ⟨125, true, (424149/1000000)⟩⟩, ⟨.polynomial 1, [14, 61, 58], ⟨345, true, (2823/10000)⟩⟩, ⟨.polynomial 40, [73, 5, 27, 37, 51], ⟨123, true, (16299/125000)⟩⟩, ⟨.polynomial 5, [74, 37, 72, 68, 51], ⟨235, true, (123189/1000000)⟩⟩, ⟨.polynomial 7, [1, 66, 69, 7, 43], ⟨234, true, (22903/200000)⟩⟩, ⟨.polynomial 7, [2, 67, 70, 8, 49], ⟨138, true, (63447/500000)⟩⟩, ⟨.polynomial 41, [67, 20, 66, 0, 28], ⟨358, true, (119369/1000000)⟩⟩]
def state37 : List Endpoint := [⟨358, true, (119369/1000000)⟩, ⟨138, true, (63447/500000)⟩, ⟨234, true, (22903/200000)⟩, ⟨235, true, (123189/1000000)⟩, ⟨123, true, (16299/125000)⟩, ⟨345, true, (2823/10000)⟩, ⟨125, true, (424149/1000000)⟩, ⟨59, true, (162519/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 9, [9, 71, 75, 11, 58], ⟨146, true, (159911/1000000)⟩⟩, ⟨.polynomial 42, [3, 0, 72, 11, 50], ⟨346, true, (24089/250000)⟩⟩, ⟨.polynomial 55, [78, 29, 76, 7, 16], ⟨45, true, (244581/1000000)⟩⟩, ⟨.polynomial 45, [37, 64, 9, 66, 34], ⟨259, true, (14241/62500)⟩⟩, ⟨.polynomial 47, [8, 17, 15, 70, 51], ⟨127, true, (19581/200000)⟩⟩, ⟨.polynomial 13, [15, 65, 71, 4, 34], ⟨147, true, (71983/500000)⟩⟩, ⟨.polynomial 15, [39, 80, 66, 82, 72, 45, 58], ⟨367, true, (83921/500000)⟩⟩, ⟨.polynomial 56, [12, 26, 72, 45, 75, 82, 54], ⟨56, true, (111111/500000)⟩⟩]
def state38 : List Endpoint := [⟨56, true, (111111/500000)⟩, ⟨367, true, (83921/500000)⟩, ⟨147, true, (71983/500000)⟩, ⟨127, true, (19581/200000)⟩, ⟨259, true, (14241/62500)⟩, ⟨45, true, (244581/1000000)⟩, ⟨346, true, (24089/250000)⟩, ⟨146, true, (159911/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 48, [40, 79, 41, 43, 27, 10, 57], ⟨36, true, (128103/500000)⟩⟩, ⟨.polynomial 49, [6, 79, 72, 26, 16, 33, 62], ⟨257, true, (196911/1000000)⟩⟩, ⟨.polynomial 17, [45, 77, 81, 86, 85, 13, 58], ⟨26, true, (237027/1000000)⟩⟩, ⟨.polynomial 50, [8, 77, 38, 43, 85, 21, 41], ⟨47, true, (195397/1000000)⟩⟩, ⟨.polynomial 51, [4, 78, 38, 44, 86, 45, 42], ⟨67, true, (141323/1000000)⟩⟩, ⟨.polynomial 52, [15, 38, 24, 80, 17, 77, 60], ⟨256, true, (23741/200000)⟩⟩, ⟨.polynomial 22, [3, 89, 85], ⟨24, true, (423027/1000000)⟩⟩, ⟨.polynomial 23, [6, 90, 13], ⟨34, true, (222781/500000)⟩⟩]
def state39 : List Endpoint := [⟨34, true, (222781/500000)⟩, ⟨24, true, (423027/1000000)⟩, ⟨256, true, (23741/200000)⟩, ⟨67, true, (141323/1000000)⟩, ⟨47, true, (195397/1000000)⟩, ⟨26, true, (237027/1000000)⟩, ⟨257, true, (196911/1000000)⟩, ⟨36, true, (128103/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨34, true, (222781/500000)⟩, ⟨24, true, (423027/1000000)⟩, ⟨256, true, (23741/200000)⟩, ⟨67, true, (141323/1000000)⟩, ⟨47, true, (195397/1000000)⟩, ⟨26, true, (237027/1000000)⟩, ⟨257, true, (196911/1000000)⟩, ⟨36, true, (128103/500000)⟩, ⟨56, true, (111111/500000)⟩, ⟨367, true, (83921/500000)⟩, ⟨147, true, (71983/500000)⟩, ⟨127, true, (19581/200000)⟩, ⟨259, true, (14241/62500)⟩, ⟨45, true, (244581/1000000)⟩, ⟨346, true, (24089/250000)⟩, ⟨358, true, (119369/1000000)⟩, ⟨234, true, (22903/200000)⟩, ⟨123, true, (16299/125000)⟩, ⟨59, true, (162519/500000)⟩, ⟨15, true, (340053/1000000)⟩, ⟨134, true, (702687/1000000)⟩, ⟨124, true, (702687/1000000)⟩, ⟨157, true, (64951/500000)⟩, ⟨17, true, (117151/1000000)⟩, ⟨27, true, (32179/250000)⟩, ⟨267, true, (18611/100000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 23, 24, 26, 27, 28, 31, 33, 34, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 25, [4, 23, 10], ⟨14, true, (228257/500000)⟩⟩, ⟨.polynomial 27, [54, 3, 47], ⟨245, true, (60941/200000)⟩⟩, ⟨.polynomial 28, [13, 27, 44], ⟨126, true, (75403/200000)⟩⟩, ⟨.polynomial 53, [17, 52, 49], ⟨345, true, (70589/250000)⟩⟩, ⟨.polynomial 29, [52, 13, 46], ⟨136, true, (176921/500000)⟩⟩, ⟨.polynomial 31, [24], ⟨13, true, (340053/1000000)⟩⟩, ⟨.polynomial 32, [26], ⟨145, false, (297313/1000000)⟩⟩, ⟨.polynomial 33, [3], ⟨135, false, (179411/250000)⟩⟩]
def state40 : List Endpoint := [⟨135, false, (179411/250000)⟩, ⟨145, false, (297313/1000000)⟩, ⟨13, true, (340053/1000000)⟩, ⟨136, true, (176921/500000)⟩, ⟨345, true, (70589/250000)⟩, ⟨126, true, (75403/200000)⟩, ⟨245, true, (60941/200000)⟩, ⟨14, true, (228257/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [48, 61, 65, 13, 2, 25, 37], ⟨136, false, (556957/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [49, 62, 66, 14, 8, 30], ⟨146, true, (80023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [50, 63, 67, 15, 28, 22, 55], ⟨569, true, (28731/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [50, 63, 66, 35, 24, 9, 56], ⟨457, true, (30823/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [51, 64, 67, 36, 20, 14, 1], ⟨567, true, (17741/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [51, 27, 70, 20, 32, 63, 60], ⟨156, true, (107111/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [50, 24, 37, 18, 74, 30, 31], ⟨237, true, (53119/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 37, 38, 71, 16, 13, 36], ⟨247, true, (387777/1000000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (387777/1000000)⟩, ⟨237, true, (53119/500000)⟩, ⟨156, true, (107111/500000)⟩, ⟨567, true, (17741/125000)⟩, ⟨457, true, (30823/200000)⟩, ⟨569, true, (28731/200000)⟩, ⟨146, true, (80023/500000)⟩, ⟨136, false, (556957/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 38, 39, 72, 16, 12, 36], ⟨347, true, (377971/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 39, 40, 73, 74, 63, 7], ⟨467, true, (12861/125000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [44, 60, 21, 41, 36, 61, 7], ⟨579, true, (139247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [51, 65, 21, 72, 73, 70, 34], ⟨368, true, (9699/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [51, 10, 17, 73, 36, 40], ⟨346, true, (48187/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [51, 67, 70, 0, 15, 20, 40], ⟨16, true, (364911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [52, 68, 71, 1, 7, 6, 28], ⟨267, true, (186389/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 33, 71, 6, 83, 24, 82], ⟨27, true, (32181/250000)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (32181/250000)⟩, ⟨267, true, (186389/1000000)⟩, ⟨16, true, (364911/1000000)⟩, ⟨346, true, (48187/500000)⟩, ⟨368, true, (9699/100000)⟩, ⟨579, true, (139247/1000000)⟩, ⟨467, true, (12861/125000)⟩, ⟨347, true, (377971/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [53, 34, 72, 7, 41, 45], ⟨127, true, (97913/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [16, 67, 34, 73, 19, 3], ⟨17, true, (58857/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,5, true⟩, [17, 68, 35, 74, 18, 75], ⟨357, false, (462453/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 69, 36, 75, 47, 17], ⟨147, true, (72029/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 70, 37, 76, 78, 14], ⟨157, true, (129997/1000000)⟩⟩, ⟨.polynomial 34, [11, 71], ⟨124, true, (351369/500000)⟩⟩, ⟨.polynomial 35, [12, 72], ⟨134, true, (351369/500000)⟩⟩, ⟨.polynomial 36, [35, 5, 3], ⟨14, true, (457169/1000000)⟩⟩]
def state43 : List Endpoint := [⟨14, true, (457169/1000000)⟩, ⟨134, true, (351369/500000)⟩, ⟨124, true, (351369/500000)⟩, ⟨157, true, (129997/1000000)⟩, ⟨147, true, (72029/500000)⟩, ⟨357, false, (462453/1000000)⟩, ⟨17, true, (58857/500000)⟩, ⟨127, true, (97913/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [88, 6, 3], ⟨15, true, (340711/1000000)⟩⟩, ⟨.polynomial 38, [89, 88, 14], ⟨59, true, (325247/1000000)⟩⟩, ⟨.polynomial 54, [40, 9, 5], ⟨125, true, (424821/1000000)⟩⟩, ⟨.polynomial 1, [14, 84, 81], ⟨345, true, (141187/500000)⟩⟩, ⟨.polynomial 40, [96, 5, 30, 52, 74], ⟨123, true, (65319/500000)⟩⟩, ⟨.polynomial 5, [97, 52, 95, 91, 74], ⟨235, true, (61613/500000)⟩⟩, ⟨.polynomial 7, [1, 89, 92, 7, 66], ⟨234, true, (28639/250000)⟩⟩, ⟨.polynomial 7, [2, 90, 93, 8, 72], ⟨138, true, (126939/1000000)⟩⟩]
def state44 : List Endpoint := [⟨138, true, (126939/1000000)⟩, ⟨234, true, (28639/250000)⟩, ⟨235, true, (61613/500000)⟩, ⟨123, true, (65319/500000)⟩, ⟨345, true, (141187/500000)⟩, ⟨125, true, (424821/1000000)⟩, ⟨59, true, (325247/1000000)⟩, ⟨15, true, (340711/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨138, true, (126939/1000000)⟩, ⟨234, true, (28639/250000)⟩, ⟨235, true, (61613/500000)⟩, ⟨123, true, (65319/500000)⟩, ⟨345, true, (141187/500000)⟩, ⟨125, true, (424821/1000000)⟩, ⟨59, true, (325247/1000000)⟩, ⟨15, true, (340711/1000000)⟩, ⟨14, true, (457169/1000000)⟩, ⟨134, true, (351369/500000)⟩, ⟨124, true, (351369/500000)⟩, ⟨157, true, (129997/1000000)⟩, ⟨147, true, (72029/500000)⟩, ⟨357, false, (462453/1000000)⟩, ⟨17, true, (58857/500000)⟩, ⟨27, true, (32181/250000)⟩, ⟨267, true, (186389/1000000)⟩, ⟨16, true, (364911/1000000)⟩, ⟨368, true, (9699/100000)⟩, ⟨247, true, (387777/1000000)⟩, ⟨156, true, (107111/500000)⟩, ⟨567, true, (17741/125000)⟩, ⟨457, true, (30823/200000)⟩, ⟨136, false, (556957/1000000)⟩, ⟨135, false, (179411/250000)⟩, ⟨145, false, (297313/1000000)⟩, ⟨13, true, (340053/1000000)⟩, ⟨136, true, (176921/500000)⟩, ⟨245, true, (60941/200000)⟩, ⟨24, true, (423027/1000000)⟩, ⟨36, true, (128103/500000)⟩, ⟨56, true, (111111/500000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 24, 26, 27, 28, 31, 32, 33, 34, 35, 38, 41, 47, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 41, [56, 18, 55, 0, 23], ⟨358, true, (23893/200000)⟩⟩, ⟨.polynomial 9, [9, 60, 64, 11, 47], ⟨146, true, (160143/1000000)⟩⟩, ⟨.polynomial 42, [3, 0, 61, 11, 39], ⟨346, true, (96399/1000000)⟩⟩, ⟨.polynomial 55, [67, 25, 65, 7, 16], ⟨45, true, (244843/1000000)⟩⟩, ⟨.polynomial 45, [32, 53, 9, 55, 29], ⟨259, true, (57049/250000)⟩⟩, ⟨.polynomial 47, [8, 17, 15, 59, 40], ⟨127, true, (97973/1000000)⟩⟩, ⟨.polynomial 13, [15, 54, 60, 4, 29], ⟨147, true, (72041/500000)⟩⟩, ⟨.polynomial 15, [34, 69, 55, 71, 61, 38, 47], ⟨367, true, (16819/100000)⟩⟩]
def state45 : List Endpoint := [⟨367, true, (16819/100000)⟩, ⟨147, true, (72041/500000)⟩, ⟨127, true, (97973/1000000)⟩, ⟨259, true, (57049/250000)⟩, ⟨45, true, (244843/1000000)⟩, ⟨346, true, (96399/1000000)⟩, ⟨146, true, (160143/1000000)⟩, ⟨358, true, (23893/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 56, [12, 25, 61, 38, 64, 71, 43], ⟨56, true, (111511/500000)⟩⟩, ⟨.polynomial 48, [35, 68, 36, 38, 26, 10, 46], ⟨36, true, (51393/200000)⟩⟩, ⟨.polynomial 49, [6, 68, 61, 25, 16, 29, 51], ⟨257, true, (98553/500000)⟩⟩, ⟨.polynomial 17, [40, 66, 70, 75, 74, 13, 47], ⟨26, true, (237051/1000000)⟩⟩, ⟨.polynomial 50, [8, 66, 34, 38, 74, 21, 36], ⟨47, true, (12239/62500)⟩⟩, ⟨.polynomial 51, [4, 67, 34, 39, 75, 40, 37], ⟨67, true, (17751/125000)⟩⟩, ⟨.polynomial 52, [15, 34, 24, 69, 17, 66, 49], ⟨256, true, (59387/500000)⟩⟩, ⟨.polynomial 22, [3, 78, 74], ⟨24, true, (423051/1000000)⟩⟩]
def state46 : List Endpoint := [⟨24, true, (423051/1000000)⟩, ⟨256, true, (59387/500000)⟩, ⟨67, true, (17751/125000)⟩, ⟨47, true, (12239/62500)⟩, ⟨26, true, (237051/1000000)⟩, ⟨257, true, (98553/500000)⟩, ⟨36, true, (51393/200000)⟩, ⟨56, true, (111511/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 23, [6, 79, 13], ⟨34, true, (111591/250000)⟩⟩, ⟨.polynomial 25, [4, 31, 10], ⟨14, true, (22881/50000)⟩⟩, ⟨.polynomial 27, [77, 3, 70], ⟨245, true, (152387/500000)⟩⟩, ⟨.polynomial 28, [13, 35, 67], ⟨126, true, (188681/500000)⟩⟩, ⟨.polynomial 53, [17, 75, 72], ⟨345, true, (282399/1000000)⟩⟩, ⟨.polynomial 29, [75, 13, 69], ⟨136, true, (35419/100000)⟩⟩, ⟨.polynomial 31, [29], ⟨13, true, (340711/1000000)⟩⟩, ⟨.polynomial 32, [32], ⟨145, false, (148631/500000)⟩⟩]
def state47 : List Endpoint := [⟨145, false, (148631/500000)⟩, ⟨13, true, (340711/1000000)⟩, ⟨136, true, (35419/100000)⟩, ⟨345, true, (282399/1000000)⟩, ⟨126, true, (188681/500000)⟩, ⟨245, true, (152387/500000)⟩, ⟨14, true, (22881/50000)⟩, ⟨34, true, (111591/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 33, [3], ⟨135, false, (717601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [71, 84, 88, 13, 2, 28, 60], ⟨136, false, (17401/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [72, 85, 89, 14, 8, 36], ⟨146, true, (80103/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [73, 86, 90, 15, 33, 22, 78], ⟨569, true, (143731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [73, 86, 89, 43, 24, 9, 79], ⟨457, true, (15417/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [74, 87, 90, 44, 20, 14, 1], ⟨567, true, (71061/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [74, 27, 93, 20, 37, 86, 83], ⟨156, true, (26789/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [73, 24, 45, 18, 97, 32, 34], ⟨237, true, (106347/1000000)⟩⟩]
def state48 : List Endpoint := [⟨237, true, (106347/1000000)⟩, ⟨156, true, (26789/125000)⟩, ⟨567, true, (71061/500000)⟩, ⟨457, true, (15417/100000)⟩, ⟨569, true, (143731/1000000)⟩, ⟨146, true, (80103/500000)⟩, ⟨136, false, (17401/31250)⟩, ⟨135, false, (717601/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 43, 46, 94, 16, 13, 42], ⟨247, true, (96963/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 44, 47, 95, 16, 12, 42], ⟨347, true, (94549/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 45, 48, 96, 97, 86, 7], ⟨467, true, (1608/15625)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [67, 83, 21, 49, 41, 84, 7], ⟨579, true, (69671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [74, 88, 21, 95, 96, 93, 35], ⟨368, true, (19401/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [74, 10, 17, 96, 38, 46], ⟨346, true, (12051/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [74, 90, 93, 0, 15, 20, 45], ⟨16, true, (73133/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [75, 91, 94, 1, 7, 6, 28], ⟨267, true, (186517/1000000)⟩⟩]
def state49 : List Endpoint := [⟨267, true, (186517/1000000)⟩, ⟨16, true, (73133/200000)⟩, ⟨346, true, (12051/125000)⟩, ⟨368, true, (19401/200000)⟩, ⟨579, true, (69671/500000)⟩, ⟨467, true, (1608/15625)⟩, ⟨347, true, (94549/250000)⟩, ⟨247, true, (96963/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨267, true, (186517/1000000)⟩, ⟨16, true, (73133/200000)⟩, ⟨346, true, (12051/125000)⟩, ⟨368, true, (19401/200000)⟩, ⟨579, true, (69671/500000)⟩, ⟨467, true, (1608/15625)⟩, ⟨347, true, (94549/250000)⟩, ⟨247, true, (96963/250000)⟩, ⟨156, true, (26789/125000)⟩, ⟨567, true, (71061/500000)⟩, ⟨457, true, (15417/100000)⟩, ⟨146, true, (80103/500000)⟩, ⟨136, false, (17401/31250)⟩, ⟨135, false, (717601/1000000)⟩, ⟨145, false, (148631/500000)⟩, ⟨13, true, (340711/1000000)⟩, ⟨136, true, (35419/100000)⟩, ⟨245, true, (152387/500000)⟩, ⟨24, true, (423051/1000000)⟩, ⟨47, true, (12239/62500)⟩, ⟨257, true, (98553/500000)⟩, ⟨36, true, (51393/200000)⟩, ⟨56, true, (111511/500000)⟩, ⟨367, true, (16819/100000)⟩, ⟨147, true, (72041/500000)⟩, ⟨358, true, (23893/200000)⟩, ⟨234, true, (28639/250000)⟩, ⟨123, true, (65319/500000)⟩, ⟨134, true, (351369/500000)⟩, ⟨124, true, (351369/500000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 24, 27, 29, 30, 31, 32, 33, 39, 41, 43, 49, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [33, 24, 52, 6, 64, 18, 63], ⟨27, true, (64363/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [34, 25, 53, 7, 28, 30], ⟨127, true, (97977/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 48, 25, 54, 17, 3], ⟨17, true, (14747/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [15, 49, 26, 55, 31, 14], ⟨147, true, (1153/8000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 50, 27, 56, 58, 12], ⟨157, true, (130041/1000000)⟩⟩, ⟨.polynomial 34, [10, 51], ⟨124, true, (351381/500000)⟩⟩, ⟨.polynomial 35, [11, 52], ⟨134, true, (351381/500000)⟩⟩, ⟨.polynomial 36, [26, 4, 3], ⟨14, true, (18317/40000)⟩⟩]
def state50 : List Endpoint := [⟨14, true, (18317/40000)⟩, ⟨134, true, (351381/500000)⟩, ⟨124, true, (351381/500000)⟩, ⟨157, true, (130041/1000000)⟩, ⟨147, true, (1153/8000)⟩, ⟨17, true, (14747/125000)⟩, ⟨127, true, (97977/1000000)⟩, ⟨27, true, (64363/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [68, 5, 3], ⟨15, true, (341017/1000000)⟩⟩, ⟨.polynomial 38, [69, 68, 13], ⟨59, true, (162671/500000)⟩⟩, ⟨.polynomial 54, [30, 8, 5], ⟨125, true, (106281/250000)⟩⟩, ⟨.polynomial 1, [13, 64, 61], ⟨345, true, (35301/125000)⟩⟩, ⟨.polynomial 40, [76, 5, 27, 38, 54], ⟨123, true, (130753/1000000)⟩⟩, ⟨.polynomial 5, [77, 38, 75, 71, 54], ⟨235, true, (123243/1000000)⟩⟩, ⟨.polynomial 7, [1, 69, 72, 7, 46], ⟨234, true, (4583/40000)⟩⟩, ⟨.polynomial 7, [2, 70, 73, 8, 52], ⟨138, true, (1587/12500)⟩⟩]
def state51 : List Endpoint := [⟨138, true, (1587/12500)⟩, ⟨234, true, (4583/40000)⟩, ⟨235, true, (123243/1000000)⟩, ⟨123, true, (130753/1000000)⟩, ⟨345, true, (35301/125000)⟩, ⟨125, true, (106281/250000)⟩, ⟨59, true, (162671/500000)⟩, ⟨15, true, (341017/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 41, [70, 19, 69, 0, 28], ⟨358, true, (119511/1000000)⟩⟩, ⟨.polynomial 9, [9, 74, 78, 11, 61], ⟨146, true, (160251/1000000)⟩⟩, ⟨.polynomial 42, [3, 0, 75, 11, 53], ⟨346, true, (4821/50000)⟩⟩, ⟨.polynomial 43, [81, 70, 10, 7, 32], ⟨45, true, (30621/125000)⟩⟩, ⟨.polynomial 45, [37, 67, 9, 69, 34], ⟨259, true, (3568/15625)⟩⟩, ⟨.polynomial 47, [8, 17, 15, 73, 54], ⟨127, true, (49003/500000)⟩⟩, ⟨.polynomial 13, [15, 68, 74, 4, 34], ⟨147, true, (144137/1000000)⟩⟩, ⟨.polynomial 15, [39, 83, 69, 85, 75, 45, 61], ⟨367, true, (168359/1000000)⟩⟩]
def state52 : List Endpoint := [⟨367, true, (168359/1000000)⟩, ⟨147, true, (144137/1000000)⟩, ⟨127, true, (49003/500000)⟩, ⟨259, true, (3568/15625)⟩, ⟨45, true, (30621/125000)⟩, ⟨346, true, (4821/50000)⟩, ⟨146, true, (160251/1000000)⟩, ⟨358, true, (119511/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 56, [12, 25, 75, 45, 78, 85, 57], ⟨56, true, (223409/1000000)⟩⟩, ⟨.polynomial 48, [40, 82, 41, 43, 26, 10, 60], ⟨36, true, (257323/1000000)⟩⟩, ⟨.polynomial 49, [6, 82, 75, 25, 16, 33, 65], ⟨257, true, (49299/250000)⟩⟩, ⟨.polynomial 17, [45, 80, 84, 89, 88, 13, 61], ⟨26, true, (11853/50000)⟩⟩, ⟨.polynomial 50, [8, 80, 38, 43, 88, 21, 41], ⟨47, true, (196023/1000000)⟩⟩, ⟨.polynomial 51, [4, 81, 38, 44, 89, 45, 42], ⟨67, true, (71167/500000)⟩⟩, ⟨.polynomial 52, [15, 38, 24, 83, 17, 80, 63], ⟨256, true, (23761/200000)⟩⟩, ⟨.polynomial 22, [3, 92, 88], ⟨24, true, (21153/50000)⟩⟩]
def state53 : List Endpoint := [⟨24, true, (21153/50000)⟩, ⟨256, true, (23761/200000)⟩, ⟨67, true, (71167/500000)⟩, ⟨47, true, (196023/1000000)⟩, ⟨26, true, (11853/50000)⟩, ⟨257, true, (49299/250000)⟩, ⟨36, true, (257323/1000000)⟩, ⟨56, true, (223409/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨24, true, (21153/50000)⟩, ⟨256, true, (23761/200000)⟩, ⟨67, true, (71167/500000)⟩, ⟨47, true, (196023/1000000)⟩, ⟨26, true, (11853/50000)⟩, ⟨257, true, (49299/250000)⟩, ⟨36, true, (257323/1000000)⟩, ⟨56, true, (223409/1000000)⟩, ⟨367, true, (168359/1000000)⟩, ⟨147, true, (144137/1000000)⟩, ⟨127, true, (49003/500000)⟩, ⟨259, true, (3568/15625)⟩, ⟨45, true, (30621/125000)⟩, ⟨346, true, (4821/50000)⟩, ⟨358, true, (119511/1000000)⟩, ⟨234, true, (4583/40000)⟩, ⟨123, true, (130753/1000000)⟩, ⟨59, true, (162671/500000)⟩, ⟨15, true, (341017/1000000)⟩, ⟨134, true, (351381/500000)⟩, ⟨124, true, (351381/500000)⟩, ⟨157, true, (130041/1000000)⟩, ⟨17, true, (14747/125000)⟩, ⟨27, true, (64363/500000)⟩, ⟨267, true, (186517/1000000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨234, false, (305278444539/500000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 22, 23, 25, 26, 27, 29, 31, 32, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 23, [6, 56, 13], ⟨34, true, (446743/1000000)⟩⟩, ⟨.polynomial 25, [4, 23, 10], ⟨14, true, (57267/125000)⟩⟩, ⟨.polynomial 27, [54, 3, 47], ⟨245, true, (60961/200000)⟩⟩, ⟨.polynomial 28, [13, 27, 44], ⟨126, true, (377523/1000000)⟩⟩, ⟨.polynomial 53, [17, 52, 49], ⟨345, true, (14121/50000)⟩⟩, ⟨.polynomial 29, [52, 13, 46], ⟨136, true, (354359/1000000)⟩⟩, ⟨.polynomial 31, [24], ⟨13, true, (341017/1000000)⟩⟩, ⟨.polynomial 32, [26], ⟨145, false, (148619/500000)⟩⟩]
def state54 : List Endpoint := [⟨145, false, (148619/500000)⟩, ⟨13, true, (341017/1000000)⟩, ⟨136, true, (354359/1000000)⟩, ⟨345, true, (14121/50000)⟩, ⟨126, true, (377523/1000000)⟩, ⟨245, true, (60961/200000)⟩, ⟨14, true, (57267/125000)⟩, ⟨34, true, (446743/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 33, [3], ⟨135, false, (35879/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [48, 61, 65, 13, 2, 25, 37], ⟨136, false, (278387/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [49, 62, 66, 14, 8, 30], ⟨146, true, (4007/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [50, 63, 67, 15, 28, 22, 55], ⟨569, true, (71883/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [50, 63, 66, 35, 24, 9, 56], ⟨457, true, (154197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [51, 64, 67, 36, 20, 14, 1], ⟨567, true, (71107/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [51, 27, 70, 20, 32, 63, 60], ⟨156, true, (42871/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [50, 24, 37, 18, 74, 30, 31], ⟨237, true, (53199/500000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (53199/500000)⟩, ⟨156, true, (42871/200000)⟩, ⟨567, true, (71107/500000)⟩, ⟨457, true, (154197/1000000)⟩, ⟨569, true, (71883/500000)⟩, ⟨146, true, (4007/25000)⟩, ⟨136, false, (278387/500000)⟩, ⟨135, false, (35879/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 37, 38, 71, 16, 13, 36], ⟨247, true, (193943/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 38, 39, 72, 16, 12, 36], ⟨347, true, (378303/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 39, 40, 73, 74, 63, 7], ⟨467, true, (51461/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [44, 60, 21, 41, 36, 61, 7], ⟨579, true, (69693/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [51, 65, 21, 72, 73, 70, 34], ⟨368, true, (24253/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [51, 10, 17, 73, 36, 40], ⟨346, true, (12053/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [51, 67, 70, 0, 15, 20, 40], ⟨16, true, (5719/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [52, 68, 71, 1, 7, 6, 28], ⟨267, true, (11661/62500)⟩⟩]
def state56 : List Endpoint := [⟨267, true, (11661/62500)⟩, ⟨16, true, (5719/15625)⟩, ⟨346, true, (12053/125000)⟩, ⟨368, true, (24253/250000)⟩, ⟨579, true, (69693/500000)⟩, ⟨467, true, (51461/500000)⟩, ⟨347, true, (378303/1000000)⟩, ⟨247, true, (193943/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 33, 71, 6, 83, 24, 82], ⟨27, true, (128727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [53, 34, 72, 7, 41, 45], ⟨127, true, (98007/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [16, 67, 34, 73, 19, 3], ⟨17, true, (59049/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [17, 68, 35, 74, 46, 16], ⟨147, true, (144157/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [18, 69, 36, 75, 77, 13], ⟨157, true, (65031/500000)⟩⟩, ⟨.polynomial 34, [10, 70], ⟨124, true, (175693/250000)⟩⟩, ⟨.polynomial 35, [11, 71], ⟨134, true, (175693/250000)⟩⟩, ⟨.polynomial 36, [34, 4, 3], ⟨14, true, (229139/500000)⟩⟩]
def state57 : List Endpoint := [⟨14, true, (229139/500000)⟩, ⟨134, true, (175693/250000)⟩, ⟨124, true, (175693/250000)⟩, ⟨157, true, (65031/500000)⟩, ⟨147, true, (144157/1000000)⟩, ⟨17, true, (59049/500000)⟩, ⟨127, true, (98007/1000000)⟩, ⟨27, true, (128727/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 37, [87, 5, 3], ⟨15, true, (8529/25000)⟩⟩, ⟨.polynomial 38, [88, 87, 13], ⟨59, true, (162693/500000)⟩⟩, ⟨.polynomial 54, [39, 8, 5], ⟨125, true, (85053/200000)⟩⟩, ⟨.polynomial 1, [13, 83, 80], ⟨345, true, (35303/125000)⟩⟩, ⟨.polynomial 40, [95, 5, 29, 51, 73], ⟨123, true, (65403/500000)⟩⟩, ⟨.polynomial 5, [96, 51, 94, 90, 73], ⟨235, true, (30813/250000)⟩⟩, ⟨.polynomial 7, [1, 88, 91, 7, 65], ⟨234, true, (114583/1000000)⟩⟩, ⟨.polynomial 7, [2, 89, 92, 8, 71], ⟨138, true, (12697/100000)⟩⟩]
def state58 : List Endpoint := [⟨138, true, (12697/100000)⟩, ⟨234, true, (114583/1000000)⟩, ⟨235, true, (30813/250000)⟩, ⟨123, true, (65403/500000)⟩, ⟨345, true, (35303/125000)⟩, ⟨125, true, (85053/200000)⟩, ⟨59, true, (162693/500000)⟩, ⟨15, true, (8529/25000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨138, true, (12697/100000)⟩, ⟨234, true, (114583/1000000)⟩, ⟨235, true, (30813/250000)⟩, ⟨123, true, (65403/500000)⟩, ⟨345, true, (35303/125000)⟩, ⟨125, true, (85053/200000)⟩, ⟨59, true, (162693/500000)⟩, ⟨15, true, (8529/25000)⟩, ⟨14, true, (229139/500000)⟩, ⟨134, true, (175693/250000)⟩, ⟨124, true, (175693/250000)⟩, ⟨157, true, (65031/500000)⟩, ⟨147, true, (144157/1000000)⟩, ⟨17, true, (59049/500000)⟩, ⟨27, true, (128727/1000000)⟩, ⟨267, true, (11661/62500)⟩, ⟨16, true, (5719/15625)⟩, ⟨368, true, (24253/250000)⟩, ⟨247, true, (193943/500000)⟩, ⟨156, true, (42871/200000)⟩, ⟨567, true, (71107/500000)⟩, ⟨457, true, (154197/1000000)⟩, ⟨136, false, (278387/500000)⟩, ⟨135, false, (35879/50000)⟩, ⟨145, false, (148619/500000)⟩, ⟨13, true, (341017/1000000)⟩, ⟨136, true, (354359/1000000)⟩, ⟨245, true, (60961/200000)⟩, ⟨24, true, (21153/50000)⟩, ⟨36, true, (257323/1000000)⟩, ⟨56, true, (223409/1000000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨49, false, (408065367939/500000000000)⟩, ⟨14, false, (742297/1000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨29, false, (276408843663/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 23, 25, 26, 27, 30, 31, 32, 33, 34, 37, 40, 46, 47, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 41, [54, 17, 53, 0, 22], ⟨358, true, (29883/250000)⟩⟩, ⟨.polynomial 9, [9, 58, 62, 11, 45], ⟨146, true, (160301/1000000)⟩⟩, ⟨.polynomial 42, [3, 0, 59, 11, 38], ⟨346, true, (96429/1000000)⟩⟩, ⟨.polynomial 43, [65, 54, 10, 7, 26], ⟨45, true, (3063/12500)⟩⟩, ⟨.polynomial 45, [31, 51, 9, 53, 28], ⟨259, true, (28553/125000)⟩⟩, ⟨.polynomial 47, [8, 17, 15, 57, 39], ⟨127, true, (4901/50000)⟩⟩, ⟨.polynomial 13, [15, 52, 58, 4, 28], ⟨147, true, (72081/500000)⟩⟩, ⟨.polynomial 15, [33, 67, 53, 69, 59, 37, 45], ⟨367, true, (168441/1000000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (168441/1000000)⟩, ⟨147, true, (72081/500000)⟩, ⟨127, true, (4901/50000)⟩, ⟨259, true, (28553/125000)⟩, ⟨45, true, (3063/12500)⟩, ⟨346, true, (96429/1000000)⟩, ⟨146, true, (160301/1000000)⟩, ⟨358, true, (29883/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 56, [12, 24, 59, 37, 62, 69, 42], ⟨56, true, (22359/100000)⟩⟩, ⟨.polynomial 48, [34, 66, 35, 37, 25, 10, 45], ⟨36, true, (257491/1000000)⟩⟩, ⟨.polynomial 49, [6, 66, 59, 24, 16, 28, 49], ⟨257, true, (197239/1000000)⟩⟩, ⟨.polynomial 17, [39, 64, 68, 73, 72, 13, 46], ⟨26, true, (29633/125000)⟩⟩, ⟨.polynomial 50, [8, 64, 33, 37, 72, 21, 35], ⟨47, true, (196117/1000000)⟩⟩, ⟨.polynomial 51, [4, 65, 33, 38, 73, 39, 36], ⟨67, true, (17811/125000)⟩⟩, ⟨.polynomial 52, [15, 33, 24, 67, 17, 64, 48], ⟨256, true, (5941/50000)⟩⟩, ⟨.polynomial 22, [3, 76, 72], ⟨24, true, (52883/125000)⟩⟩]
def state60 : List Endpoint := [⟨24, true, (52883/125000)⟩, ⟨256, true, (5941/50000)⟩, ⟨67, true, (17811/125000)⟩, ⟨47, true, (196117/1000000)⟩, ⟨26, true, (29633/125000)⟩, ⟨257, true, (197239/1000000)⟩, ⟨36, true, (257491/1000000)⟩, ⟨56, true, (22359/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 23, [6, 77, 13], ⟨34, true, (11173/25000)⟩⟩, ⟨.polynomial 25, [4, 30, 10], ⟨14, true, (458377/1000000)⟩⟩, ⟨.polynomial 27, [75, 3, 68], ⟨245, true, (15241/50000)⟩⟩, ⟨.polynomial 28, [13, 34, 65], ⟨126, true, (94399/250000)⟩⟩, ⟨.polynomial 53, [17, 73, 70], ⟨345, true, (282429/1000000)⟩⟩, ⟨.polynomial 29, [73, 13, 67], ⟨136, true, (354441/1000000)⟩⟩, ⟨.polynomial 31, [29], ⟨13, true, (8529/25000)⟩⟩, ⟨.polynomial 33, [2], ⟨135, false, (717571/1000000)⟩⟩]
def state61 : List Endpoint := [⟨135, false, (717571/1000000)⟩, ⟨13, true, (8529/25000)⟩, ⟨136, true, (354441/1000000)⟩, ⟨345, true, (282429/1000000)⟩, ⟨126, true, (94399/250000)⟩, ⟨245, true, (15241/50000)⟩, ⟨14, true, (458377/1000000)⟩, ⟨34, true, (11173/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [68, 81, 85, 12, 1, 27, 58], ⟨136, false, (556747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [69, 82, 86, 13, 7, 35], ⟨146, true, (32063/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [70, 83, 87, 14, 32, 21, 75], ⟨569, true, (71891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [70, 83, 86, 41, 23, 8, 76], ⟨457, true, (154211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 25, 89, 18, 35, 82, 79], ⟨156, true, (107187/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [69, 22, 42, 16, 93, 30, 32], ⟨237, true, (53211/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [68, 41, 43, 90, 14, 11, 40], ⟨247, true, (193951/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 42, 44, 91, 14, 10, 40], ⟨347, true, (23647/62500)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (23647/62500)⟩, ⟨247, true, (193951/500000)⟩, ⟨237, true, (53211/500000)⟩, ⟨156, true, (107187/500000)⟩, ⟨457, true, (154211/1000000)⟩, ⟨569, true, (71891/500000)⟩, ⟨146, true, (32063/200000)⟩, ⟨136, false, (556747/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨347, true, (23647/62500)⟩, ⟨247, true, (193951/500000)⟩, ⟨237, true, (53211/500000)⟩, ⟨156, true, (107187/500000)⟩, ⟨457, true, (154211/1000000)⟩, ⟨569, true, (71891/500000)⟩, ⟨146, true, (32063/200000)⟩, ⟨136, false, (556747/1000000)⟩, ⟨135, false, (717571/1000000)⟩, ⟨13, true, (8529/25000)⟩, ⟨136, true, (354441/1000000)⟩, ⟨126, true, (94399/250000)⟩, ⟨14, true, (458377/1000000)⟩, ⟨24, true, (52883/125000)⟩, ⟨256, true, (5941/50000)⟩, ⟨67, true, (17811/125000)⟩, ⟨47, true, (196117/1000000)⟩, ⟨257, true, (197239/1000000)⟩, ⟨36, true, (257491/1000000)⟩, ⟨56, true, (22359/100000)⟩, ⟨367, true, (168441/1000000)⟩, ⟨147, true, (72081/500000)⟩, ⟨358, true, (29883/250000)⟩, ⟨234, true, (114583/1000000)⟩, ⟨59, true, (162693/500000)⟩, ⟨15, true, (8529/25000)⟩, ⟨134, true, (175693/250000)⟩, ⟨157, true, (65031/500000)⟩, ⟨17, true, (59049/500000)⟩, ⟨16, false, (594931/1000000)⟩, ⟨346, false, (124847/500000)⟩, ⟨138, false, (84569912527/125000000000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨245, false, (76809148801/125000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨38, false, (515974946633/1000000000000)⟩, ⟨34, false, (159670859767/200000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (282153/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 31, 33, 38, 39, 41, 43, 45, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [36, 27, 28, 54, 55, 44, 6], ⟨467, true, (6433/62500)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [30, 42, 16, 29, 25, 43, 6], ⟨579, true, (139407/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [37, 46, 16, 53, 54, 51, 24], ⟨368, true, (19403/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [37, 9, 14, 54, 26, 29], ⟨346, true, (96431/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [37, 48, 51, 0, 13, 16, 29], ⟨16, true, (18309/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [38, 49, 52, 1, 7, 6, 22], ⟨267, true, (46651/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [38, 27, 52, 6, 64, 19, 63], ⟨27, true, (16091/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [14, 48, 27, 53, 16, 2], ⟨17, true, (23631/200000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (23631/200000)⟩, ⟨27, true, (16091/125000)⟩, ⟨267, true, (46651/250000)⟩, ⟨16, true, (18309/50000)⟩, ⟨346, true, (96431/1000000)⟩, ⟨368, true, (19403/200000)⟩, ⟨579, true, (139407/1000000)⟩, ⟨467, true, (6433/62500)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [15, 49, 28, 54, 40, 38], ⟨347, false, (61383/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 50, 29, 55, 35, 15], ⟨147, true, (144171/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 51, 30, 56, 58, 13], ⟨157, true, (16259/125000)⟩⟩, ⟨.polynomial 34, [10, 52], ⟨124, true, (351389/500000)⟩⟩, ⟨.polynomial 35, [11, 53], ⟨134, true, (351389/500000)⟩⟩, ⟨.polynomial 57, [6, 66, 63], ⟨29, true, (39341/125000)⟩⟩, ⟨.polynomial 58, [32, 69, 10], ⟨34, true, (223461/500000)⟩⟩, ⟨.polynomial 36, [31, 7, 5], ⟨14, true, (458443/1000000)⟩⟩]
def state64 : List Endpoint := [⟨14, true, (458443/1000000)⟩, ⟨34, true, (223461/500000)⟩, ⟨29, true, (39341/125000)⟩, ⟨134, true, (351389/500000)⟩, ⟨124, true, (351389/500000)⟩, ⟨157, true, (16259/125000)⟩, ⟨147, true, (144171/1000000)⟩, ⟨347, false, (61383/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 37, [70, 8, 5], ⟨15, true, (341227/1000000)⟩⟩, ⟨.polynomial 38, [71, 70, 15], ⟨59, true, (325407/1000000)⟩⟩, ⟨.polynomial 1, [14, 65, 62], ⟨345, true, (282431/1000000)⟩⟩, ⟨.polynomial 59, [18, 62, 59], ⟨478, true, (9029/31250)⟩⟩, ⟨.polynomial 40, [78, 7, 29, 43, 58], ⟨123, true, (13083/100000)⟩⟩, ⟨.polynomial 5, [79, 43, 77, 73, 58], ⟨235, true, (24651/200000)⟩⟩, ⟨.polynomial 7, [1, 71, 74, 9, 53], ⟨234, true, (114587/1000000)⟩⟩, ⟨.polynomial 9, [7, 74, 78, 11, 62], ⟨146, true, (6413/40000)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (6413/40000)⟩, ⟨234, true, (114587/1000000)⟩, ⟨235, true, (24651/200000)⟩, ⟨123, true, (13083/100000)⟩, ⟨478, true, (9029/31250)⟩, ⟨345, true, (282431/1000000)⟩, ⟨59, true, (325407/1000000)⟩, ⟨15, true, (341227/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨146, true, (6413/40000)⟩, ⟨234, true, (114587/1000000)⟩, ⟨235, true, (24651/200000)⟩, ⟨123, true, (13083/100000)⟩, ⟨478, true, (9029/31250)⟩, ⟨345, true, (282431/1000000)⟩, ⟨59, true, (325407/1000000)⟩, ⟨15, true, (341227/1000000)⟩, ⟨34, true, (223461/500000)⟩, ⟨29, true, (39341/125000)⟩, ⟨134, true, (351389/500000)⟩, ⟨124, true, (351389/500000)⟩, ⟨157, true, (16259/125000)⟩, ⟨147, true, (144171/1000000)⟩, ⟨347, false, (61383/100000)⟩, ⟨17, true, (23631/200000)⟩, ⟨267, true, (46651/250000)⟩, ⟨368, true, (19403/200000)⟩, ⟨247, true, (193951/500000)⟩, ⟨457, true, (154211/1000000)⟩, ⟨136, false, (556747/1000000)⟩, ⟨135, false, (717571/1000000)⟩, ⟨13, true, (8529/25000)⟩, ⟨136, true, (354441/1000000)⟩, ⟨24, true, (52883/125000)⟩, ⟨56, true, (22359/100000)⟩, ⟨134, false, (214786819547/250000000000)⟩, ⟨345, false, (217847/500000)⟩, ⟨124, false, (217064367313/250000000000)⟩, ⟨15, false, (315281000889/500000000000)⟩, ⟨24, false, (67359080407/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (35213180453/250000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (282153/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 25, 28, 31, 32, 33, 34, 37, 43, 56, 57, 58, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 82] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 42, [1, 0, 41, 10, 28], ⟨346, true, (96433/1000000)⟩⟩, ⟨.polynomial 43, [46, 37, 8, 6, 22], ⟨45, true, (15317/62500)⟩⟩, ⟨.polynomial 47, [5, 15, 13, 39, 28], ⟨127, true, (98027/1000000)⟩⟩, ⟨.polynomial 13, [13, 35, 40, 3, 23], ⟨147, true, (72087/500000)⟩⟩, ⟨.polynomial 15, [27, 47, 36, 49, 41, 29, 33], ⟨367, true, (1053/6250)⟩⟩, ⟨.polynomial 60, [27, 23, 42, 29, 20, 6, 33], ⟨37, true, (53331/250000)⟩⟩, ⟨.polynomial 17, [30, 44, 47, 51, 50, 8, 33], ⟨26, true, (47413/200000)⟩⟩, ⟨.polynomial 50, [5, 44, 26, 29, 50, 17, 28], ⟨47, true, (98081/500000)⟩⟩]
def state66 : List Endpoint := [⟨47, true, (98081/500000)⟩, ⟨26, true, (47413/200000)⟩, ⟨37, true, (53331/250000)⟩, ⟨367, true, (1053/6250)⟩, ⟨147, true, (72087/500000)⟩, ⟨127, true, (98027/1000000)⟩, ⟨45, true, (15317/62500)⟩, ⟨346, true, (96433/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 61, [16, 39, 0, 25, 2, 42, 22], ⟨68, true, (26207/200000)⟩⟩, ⟨.polynomial 25, [1, 24, 5], ⟨14, true, (458491/1000000)⟩⟩, ⟨.polynomial 62, [54, 1, 44], ⟨48, true, (63407/200000)⟩⟩, ⟨.polynomial 28, [8, 27, 43], ⟨126, true, (377631/1000000)⟩⟩, ⟨.polynomial 53, [11, 50, 47], ⟨345, true, (282433/1000000)⟩⟩, ⟨.polynomial 31, [20], ⟨13, true, (341227/1000000)⟩⟩, ⟨.polynomial 33, [1], ⟨135, false, (717567/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [45, 56, 59, 8, 1, 18, 41], ⟨136, false, (111347/200000)⟩⟩]
def state67 : List Endpoint := [⟨136, false, (111347/200000)⟩, ⟨135, false, (717567/1000000)⟩, ⟨13, true, (341227/1000000)⟩, ⟨345, true, (282433/1000000)⟩, ⟨126, true, (377631/1000000)⟩, ⟨48, true, (63407/200000)⟩, ⟨14, true, (458491/1000000)⟩, ⟨68, true, (26207/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [46, 57, 60, 9, 6, 27], ⟨146, true, (160331/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 29, 32, 60, 61, 52, 0], ⟨467, true, (10293/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [46, 1, 6, 59, 19, 28], ⟨346, true, (48217/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [46, 54, 57, 0, 5, 9, 26], ⟨16, true, (366257/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [4, 52, 15, 57, 6, 0], ⟨17, true, (118181/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 53, 16, 58, 31, 4], ⟨147, true, (72089/500000)⟩⟩]
def state68 : List Endpoint := [⟨147, true, (72089/500000)⟩, ⟨17, true, (118181/1000000)⟩, ⟨16, true, (366257/1000000)⟩, ⟨346, true, (48217/500000)⟩, ⟨467, true, (10293/100000)⟩, ⟨146, true, (160331/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-39341/125000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-458491/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-325407/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [((717567/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-351389/500000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((717567/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-9029/31250),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-118181/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-10293/100000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-160331/1000000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-72089/500000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor28 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-63407/200000),[])]
def factor29 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (39341/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((39341/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (458491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((458491/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (325407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((325407/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (282433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((282433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (351389/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((351389/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (717567/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((717567/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (9029/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((9029/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (118181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((118181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (10293/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((10293/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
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
  · have he := hb (⟨146, true, (160331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((160331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (72089/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((72089/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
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
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨48, true, (63407/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((63407/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((145253/1000000),(16277/40000)), ((5539/25000),(108117/200000)), ((292507/500000),(861709/1000000)), ((292507/500000),(32389/40000)), ((292507/500000),(32389/40000)), ((149701/250000),(215883/250000)), ((336509/500000),(430909/500000)), ((359119/1000000),(667977/1000000)), ((163409/1000000),(406711/1000000)), ((214329/500000),(11123/15625)), ((768071/1000000),1), ((145253/1000000),(118301/250000)), ((32369/250000),(439227/1000000)), ((777201/1000000),1)]

def box0 : Box := [((129391/1000000),(82637/200000)), ((21523/125000),(281041/500000)), ((282153/500000),(870243/1000000)), ((282153/500000),(424737/500000)), ((282153/500000),(424737/500000)), ((293941/500000),(217919/250000)), ((650667/1000000),(220/251)), ((312213/1000000),(712319/1000000)), ((441/3125),(222511/500000)), ((95619/250000),(22903/31250)), ((1187/1600),1), ((26551/200000),(65739/125000)), ((62643/500000),(95141/200000)), ((91513/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(129391/1000000)⟩, ⟨1,1,true,(21523/125000)⟩, ⟨2,0,false,(82637/200000)⟩, ⟨2,5,true,(293941/500000)⟩, ⟨3,12,false,(95141/200000)⟩, ⟨4,11,true,(26551/200000)⟩, ⟨5,2,false,(870243/1000000)⟩, ⟨5,10,true,(1187/1600)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((129391/1000000),(82637/200000)), ((21523/125000),(281041/500000)), ((282153/500000),(870243/1000000)), ((572373/1000000),(424737/500000)), ((282153/500000),(825007/1000000)), ((293941/500000),(86709/100000)), ((650667/1000000),(27207/31250)), ((312213/1000000),(712319/1000000)), ((80101/500000),(222511/500000)), ((95619/250000),(22903/31250)), ((1187/1600),1), ((26551/200000),(256537/500000)), ((62643/500000),(95141/200000)), ((95399/125000),1)]
def cutGroup1 : List Cut := [⟨6,4,false,(835899/1000000)⟩, ⟨7,3,true,(572373/1000000)⟩, ⟨8,4,false,(825007/1000000)⟩, ⟨9,5,false,(86709/100000)⟩, ⟨9,13,true,(95399/125000)⟩, ⟨10,6,false,(27207/31250)⟩, ⟨11,11,false,(256537/500000)⟩, ⟨12,8,true,(80101/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((129391/1000000),(82637/200000)), ((21523/125000),(281041/500000)), ((282153/500000),(870243/1000000)), ((572373/1000000),(424737/500000)), ((282153/500000),(825007/1000000)), ((293941/500000),(86709/100000)), ((328653/500000),(27207/31250)), ((328151/1000000),(695297/1000000)), ((80101/500000),(433567/1000000)), ((205587/500000),(72009/100000)), ((1187/1600),1), ((26551/200000),(256537/500000)), ((62643/500000),(95141/200000)), ((95399/125000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(14179/20000)⟩, ⟨14,9,false,(731171/1000000)⟩, ⟨15,7,false,(695297/1000000)⟩, ⟨16,9,false,(72009/100000)⟩, ⟨17,9,true,(205587/500000)⟩, ⟨18,7,true,(328151/1000000)⟩, ⟨19,8,false,(433567/1000000)⟩, ⟨20,6,true,(328653/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((66613/500000),(82637/200000)), ((21523/125000),(109819/200000)), ((572373/1000000),(870157/1000000)), ((572373/1000000),(825007/1000000)), ((572373/1000000),(825007/1000000)), ((293941/500000),(86709/100000)), ((328653/500000),(27207/31250)), ((328151/1000000),(695297/1000000)), ((80101/500000),(433567/1000000)), ((205587/500000),(72009/100000)), ((1187/1600),1), ((66613/500000),(256537/500000)), ((63363/500000),(95141/200000)), ((95399/125000),1)]
def cutGroup3 : List Cut := [⟨21,0,true,(66613/500000)⟩, ⟨22,11,true,(66613/500000)⟩, ⟨23,2,false,(870157/1000000)⟩, ⟨24,12,true,(63363/500000)⟩, ⟨25,3,false,(825007/1000000)⟩, ⟨25,4,true,(572373/1000000)⟩, ⟨26,1,false,(109819/200000)⟩, ⟨27,2,true,(572373/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((66621/500000),(408599/1000000)), ((201381/1000000),(109819/200000)), ((572373/1000000),(432211/500000)), ((572373/1000000),(825007/1000000)), ((572373/1000000),(825007/1000000)), ((591733/1000000),(86709/100000)), ((328653/500000),(27207/31250)), ((328151/1000000),(695297/1000000)), ((80101/500000),(433567/1000000)), ((205587/500000),(72009/100000)), ((1187/1600),1), ((6953/50000),(126993/250000)), ((63363/500000),(449577/1000000)), ((95399/125000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(66621/500000)⟩, ⟨1,1,true,(201381/1000000)⟩, ⟨28,11,false,(126993/250000)⟩, ⟨2,0,false,(408599/1000000)⟩, ⟨2,5,true,(591733/1000000)⟩, ⟨3,12,false,(449577/1000000)⟩, ⟨4,11,true,(6953/50000)⟩, ⟨5,2,false,(432211/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((66621/500000),(408599/1000000)), ((201381/1000000),(109819/200000)), ((572373/1000000),(432211/500000)), ((290009/500000),(825007/1000000)), ((572373/1000000),(51109/62500)), ((591733/1000000),(108177/125000)), ((328653/500000),(432211/500000)), ((328151/1000000),(695297/1000000)), ((161411/1000000),(433567/1000000)), ((205587/500000),(72009/100000)), ((378589/500000),1), ((6953/50000),(480963/1000000)), ((63363/500000),(449577/1000000)), ((768729/1000000),1)]
def cutGroup5 : List Cut := [⟨5,10,true,(378589/500000)⟩, ⟨7,3,true,(290009/500000)⟩, ⟨8,4,false,(51109/62500)⟩, ⟨9,5,false,(108177/125000)⟩, ⟨9,13,true,(768729/1000000)⟩, ⟨10,6,false,(432211/500000)⟩, ⟨11,11,false,(480963/1000000)⟩, ⟨12,8,true,(161411/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((66621/500000),(408599/1000000)), ((201381/1000000),(109819/200000)), ((572373/1000000),(432211/500000)), ((290009/500000),(825007/1000000)), ((572373/1000000),(51109/62500)), ((591733/1000000),(108177/125000)), ((665373/1000000),(432211/500000)), ((43181/125000),(21111/31250)), ((161411/1000000),(103623/250000)), ((83611/200000),(178679/250000)), ((378589/500000),1), ((6953/50000),(480963/1000000)), ((63363/500000),(449577/1000000)), ((768729/1000000),1)]
def cutGroup6 : List Cut := [⟨13,7,false,(685303/1000000)⟩, ⟨15,7,false,(169631/250000)⟩, ⟨16,9,false,(178679/250000)⟩, ⟨17,9,true,(83611/200000)⟩, ⟨29,7,false,(21111/31250)⟩, ⟨18,7,true,(43181/125000)⟩, ⟨19,8,false,(103623/250000)⟩, ⟨20,6,true,(665373/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((70131/500000),(408599/1000000)), ((201381/1000000),(54509/100000)), ((290009/500000),(108023/125000)), ((290009/500000),(51109/62500)), ((290009/500000),(51109/62500)), ((591733/1000000),(108177/125000)), ((665373/1000000),(432211/500000)), ((43181/125000),(21111/31250)), ((161411/1000000),(103623/250000)), ((83611/200000),(178679/250000)), ((378589/500000),1), ((70131/500000),(480963/1000000)), ((16031/125000),(449577/1000000)), ((768729/1000000),1)]
def cutGroup7 : List Cut := [⟨21,0,true,(70131/500000)⟩, ⟨22,11,true,(70131/500000)⟩, ⟨23,2,false,(108023/125000)⟩, ⟨24,12,true,(16031/125000)⟩, ⟨25,3,false,(51109/62500)⟩, ⟨25,4,true,(290009/500000)⟩, ⟨26,1,false,(54509/100000)⟩, ⟨27,2,true,(290009/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((140313/1000000),(16277/40000)), ((5539/25000),(54509/100000)), ((290009/500000),(430909/500000)), ((290009/500000),(51109/62500)), ((290009/500000),(51109/62500)), ((149701/250000),(108177/125000)), ((665373/1000000),(432211/500000)), ((43181/125000),(21111/31250)), ((161411/1000000),(103623/250000)), ((83611/200000),(178679/250000)), ((768071/1000000),1), ((144719/1000000),(480963/1000000)), ((16031/125000),(439227/1000000)), ((768729/1000000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(140313/1000000)⟩, ⟨1,1,true,(5539/25000)⟩, ⟨2,0,false,(16277/40000)⟩, ⟨2,5,true,(149701/250000)⟩, ⟨3,12,false,(439227/1000000)⟩, ⟨4,11,true,(144719/1000000)⟩, ⟨5,2,false,(430909/500000)⟩, ⟨5,10,true,(768071/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((140313/1000000),(16277/40000)), ((5539/25000),(54509/100000)), ((290009/500000),(430909/500000)), ((292507/500000),(51109/62500)), ((290009/500000),(32389/40000)), ((149701/250000),(215883/250000)), ((665373/1000000),(430909/500000)), ((43181/125000),(21111/31250)), ((163409/1000000),(103623/250000)), ((83611/200000),(178679/250000)), ((768071/1000000),1), ((144719/1000000),(118301/250000)), ((16031/125000),(439227/1000000)), ((777201/1000000),1)]
def cutGroup9 : List Cut := [⟨6,4,false,(163433/200000)⟩, ⟨7,3,true,(292507/500000)⟩, ⟨8,4,false,(32389/40000)⟩, ⟨9,5,false,(215883/250000)⟩, ⟨9,13,true,(777201/1000000)⟩, ⟨10,6,false,(430909/500000)⟩, ⟨11,11,false,(118301/250000)⟩, ⟨12,8,true,(163409/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((145253/1000000),(16277/40000)), ((5539/25000),(54509/100000)), ((290009/500000),(430909/500000)), ((292507/500000),(51109/62500)), ((290009/500000),(32389/40000)), ((149701/250000),(215883/250000)), ((336509/500000),(430909/500000)), ((359119/1000000),(667977/1000000)), ((163409/1000000),(406711/1000000)), ((214329/500000),(11123/15625)), ((768071/1000000),1), ((144719/1000000),(118301/250000)), ((16031/125000),(439227/1000000)), ((777201/1000000),1)]
def cutGroup10 : List Cut := [⟨15,7,false,(134547/200000)⟩, ⟨16,9,false,(11123/15625)⟩, ⟨17,9,true,(214329/500000)⟩, ⟨29,7,false,(667977/1000000)⟩, ⟨18,7,true,(359119/1000000)⟩, ⟨19,8,false,(406711/1000000)⟩, ⟨20,6,true,(336509/500000)⟩, ⟨21,0,true,(145253/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨22,11,true,(145253/1000000)⟩, ⟨23,2,false,(861709/1000000)⟩, ⟨24,12,true,(32369/250000)⟩, ⟨25,3,false,(32389/40000)⟩, ⟨25,4,true,(292507/500000)⟩, ⟨26,1,false,(108117/200000)⟩, ⟨27,2,true,(292507/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  exact coordinate_bounds p hbox hs hstate68


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpp.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmmm
