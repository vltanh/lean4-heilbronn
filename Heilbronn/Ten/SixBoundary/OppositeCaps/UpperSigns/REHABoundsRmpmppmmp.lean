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

/-! The scalar contradiction of the RE/HA route BoundsRmpmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmmp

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb18 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((8549171059601/12550000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (8549171059601/12550000000000)⟩, ⟨358, false, (232313/500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41163409677781/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (21586590322219/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((26007627453/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (8549171059601/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((8549171059601/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (232313/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((232313/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26007627453/31500500000))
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
    cap_seed hs (2,4,5) true (41163409677781/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41163409677781/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21586590322219/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21586590322219/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,5) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267687/500000))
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
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [[(-1,[235, 17]), (-1,[135, 27]), (1,[125, 37]), (-1,[123, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [[(-1,[46, 359]), (1,[469, 35]), (-1,[69, 345]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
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
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(1,[235, 145]), (-1,[245, 135]), (1,[125, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.2
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 52, 30], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [6, 44, 31], ⟨136, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [5, 42, 40], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [6, 40, 30], ⟨357, false, (138099/200000)⟩⟩, ⟨.polynomial 4, [77, 68, 75, 72, 23], ⟨13, true, (109763/1000000)⟩⟩, ⟨.polynomial 5, [72, 66, 70, 69, 20], ⟨56, true, (98807/1000000)⟩⟩, ⟨.polynomial 6, [79, 55, 75, 62, 25], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 7, [80, 48, 2, 63, 23], ⟨123, true, (4343/40000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (4343/40000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨56, true, (98807/1000000)⟩, ⟨13, true, (109763/1000000)⟩, ⟨357, false, (138099/200000)⟩, ⟨156, false, (100899/200000)⟩, ⟨136, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 46, 3, 48, 11], ⟨36, true, (182063/1000000)⟩⟩, ⟨.polynomial 9, [54, 47, 53, 49, 12], ⟨346, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [76, 62, 75, 63, 30], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 11, [64, 34, 58, 0, 10], ⟨147, true, (22227/200000)⟩⟩, ⟨.polynomial 12, [53, 1, 50, 46, 17], ⟨156, true, (143151/1000000)⟩⟩, ⟨.polynomial 13, [54, 36, 50, 0, 11], ⟨157, true, (7047/62500)⟩⟩, ⟨.polynomial 14, [64, 52, 62, 54, 11], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [4, 88, 53, 87, 5, 86, 20], ⟨26, true, (28677/250000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (28677/250000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨157, true, (7047/62500)⟩, ⟨156, true, (143151/1000000)⟩, ⟨147, true, (22227/200000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨346, true, (2259/20000)⟩, ⟨36, true, (182063/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 79, 39, 84, 53, 10, 30], ⟨367, true, (128677/1000000)⟩⟩, ⟨.polynomial 17, [71, 78, 51, 1, 68, 82, 25], ⟨56, true, (141473/1000000)⟩⟩, ⟨.polynomial 18, [74, 78, 59, 88, 10, 81, 25], ⟨37, true, (119841/1000000)⟩⟩, ⟨.polynomial 19, [73, 79, 53, 89, 72, 82, 26], ⟨47, true, (24299/200000)⟩⟩, ⟨.polynomial 20, [74, 79, 54, 89, 73, 82, 27], ⟨49, true, (302659/1000000)⟩⟩, ⟨.polynomial 21, [87, 61, 82, 66, 86, 62, 37], ⟨146, true, (142553/1000000)⟩⟩, ⟨.polynomial 22, [87, 61, 80, 67, 1, 62, 38], ⟨469, true, (10103/100000)⟩⟩, ⟨.polynomial 23, [68, 46, 57, 6, 64, 52, 28], ⟨567, true, (13109/125000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (13109/125000)⟩, ⟨469, true, (10103/100000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨49, true, (302659/1000000)⟩, ⟨47, true, (24299/200000)⟩, ⟨37, true, (119841/1000000)⟩, ⟨56, true, (141473/1000000)⟩, ⟨367, true, (128677/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [92, 45, 87, 60, 5, 49, 20], ⟨68, true, (50387/500000)⟩⟩, ⟨.polynomial 25, [98, 49, 81, 82, 93, 71, 44], ⟨379, true, (61149/500000)⟩⟩, ⟨.polynomial 26, [10, 91, 78], ⟨24, true, (75177/250000)⟩⟩, ⟨.polynomial 27, [90, 87, 13], ⟨15, true, (4668/15625)⟩⟩, ⟨.polynomial 28, [13, 78, 68], ⟨235, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [19, 12, 58], ⟨347, true, (334627/1000000)⟩⟩, ⟨.polynomial 30, [70, 13, 6], ⟨357, true, (326549/1000000)⟩⟩, ⟨.polynomial 31, [68, 14, 54], ⟨136, true, (314677/1000000)⟩⟩]
def state3 : List Endpoint := [⟨136, true, (314677/1000000)⟩, ⟨357, true, (326549/1000000)⟩, ⟨347, true, (334627/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨15, true, (4668/15625)⟩, ⟨24, true, (75177/250000)⟩, ⟨379, true, (61149/500000)⟩, ⟨68, true, (50387/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4], ⟨13, true, (4668/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [53, 85, 98, 17, 104, 41], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [52, 80, 91, 104, 101, 88, 65], ⟨457, true, (27337/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [52, 25, 100, 26, 7, 76, 69], ⟨156, true, (105833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 26, 101, 27, 99, 5, 1], ⟨567, true, (128909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [54, 27, 102, 28, 99, 76, 68], ⟨569, true, (139357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 26, 98, 18, 100, 69, 64], ⟨579, true, (30113/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [53, 25, 99, 102, 12, 93, 92], ⟨247, true, (170593/500000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (170593/500000)⟩, ⟨579, true, (30113/250000)⟩, ⟨569, true, (139357/1000000)⟩, ⟨567, true, (128909/1000000)⟩, ⟨156, true, (105833/500000)⟩, ⟨457, true, (27337/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨13, true, (4668/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨247, true, (170593/500000)⟩, ⟨579, true, (30113/250000)⟩, ⟨569, true, (139357/1000000)⟩, ⟨567, true, (128909/1000000)⟩, ⟨156, true, (105833/500000)⟩, ⟨457, true, (27337/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨13, true, (4668/15625)⟩, ⟨136, true, (314677/1000000)⟩, ⟨347, true, (334627/1000000)⟩, ⟨235, true, (288863/1000000)⟩, ⟨24, true, (75177/250000)⟩, ⟨379, true, (61149/500000)⟩, ⟨68, true, (50387/500000)⟩, ⟨469, true, (10103/100000)⟩, ⟨146, true, (142553/1000000)⟩, ⟨47, true, (24299/200000)⟩, ⟨56, true, (141473/1000000)⟩, ⟨26, true, (28677/250000)⟩, ⟨157, true, (7047/62500)⟩, ⟨346, true, (2259/20000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (8549171059601/12550000000000)⟩, ⟨358, false, (232313/500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41163409677781/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 20, 22, 24, 26, 30, 33, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 61, 62, 63, 65, 66, 68, 71, 72, 73, 74, 75, 77, 79, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 97, 100, 101, 103, 105, 107, 108, 109, 110, 111, 113] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [36, 19, 66, 68, 18, 60, 59], ⟨267, true, (61459/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 20, 67, 69, 70, 49, 16], ⟨467, true, (49991/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [37, 45, 15, 19, 77, 12, 66], ⟨236, true, (115519/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,3, false⟩, [37, 4, 68, 71, 78, 13, 24], ⟨237, true, (125157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [35, 52, 64, 65, 77, 20, 72], ⟨67, true, (97039/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [11, 47, 4, 63, 67, 20], ⟨147, true, (61973/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [34, 47, 63, 64, 3, 14, 56], ⟨367, true, (134947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [34, 22, 15, 27, 82, 18, 81], ⟨26, true, (16757/100000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (16757/100000)⟩, ⟨367, true, (134947/1000000)⟩, ⟨147, true, (61973/500000)⟩, ⟨67, true, (97039/1000000)⟩, ⟨237, true, (125157/1000000)⟩, ⟨236, true, (115519/1000000)⟩, ⟨467, true, (49991/500000)⟩, ⟨267, true, (61459/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [35, 2, 59, 17, 64, 33], ⟨357, false, (161611/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [36, 3, 60, 18, 33, 56, 31], ⟨578, false, (677107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [36, 24, 60, 30, 6, 10, 67], ⟨267, true, (124891/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [36, 15, 19, 64, 36], ⟨136, false, (571829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 15, 5, 65, 66, 59, 57], ⟨468, true, (59879/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 55, 6, 64, 20, 80], ⟨17, true, (93963/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [2, 56, 7, 65, 69, 29], ⟨147, true, (136053/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [3, 57, 8, 66, 67, 59, 17], ⟨579, true, (130789/1000000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (130789/1000000)⟩, ⟨147, true, (136053/1000000)⟩, ⟨17, true, (93963/1000000)⟩, ⟨468, true, (59879/500000)⟩, ⟨136, false, (571829/1000000)⟩, ⟨267, true, (124891/1000000)⟩, ⟨578, false, (677107/1000000)⟩, ⟨357, false, (161611/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [39, 57, 28, 67, 91, 90, 88], ⟨27, true, (118393/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [7, 57, 60, 20, 27, 13, 81], ⟨236, true, (62159/500000)⟩⟩, ⟨.polynomial 33, [16, 60], ⟨124, true, (87479/125000)⟩⟩, ⟨.polynomial 34, [17, 61], ⟨134, true, (87479/125000)⟩⟩, ⟨.polynomial 35, [23, 62], ⟨135, true, (728759/1000000)⟩⟩, ⟨.polynomial 36, [13, 90, 82], ⟨24, true, (35357/100000)⟩⟩, ⟨.polynomial 37, [38, 8, 7], ⟨14, true, (351511/1000000)⟩⟩, ⟨.polynomial 38, [91, 88, 7], ⟨59, true, (316789/1000000)⟩⟩]
def state7 : List Endpoint := [⟨59, true, (316789/1000000)⟩, ⟨14, true, (351511/1000000)⟩, ⟨24, true, (35357/100000)⟩, ⟨135, true, (728759/1000000)⟩, ⟨134, true, (87479/125000)⟩, ⟨124, true, (87479/125000)⟩, ⟨236, true, (62159/500000)⟩, ⟨27, true, (118393/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨59, true, (316789/1000000)⟩, ⟨14, true, (351511/1000000)⟩, ⟨24, true, (35357/100000)⟩, ⟨135, true, (728759/1000000)⟩, ⟨134, true, (87479/125000)⟩, ⟨124, true, (87479/125000)⟩, ⟨236, true, (62159/500000)⟩, ⟨27, true, (118393/1000000)⟩, ⟨147, true, (136053/1000000)⟩, ⟨17, true, (93963/1000000)⟩, ⟨468, true, (59879/500000)⟩, ⟨136, false, (571829/1000000)⟩, ⟨267, true, (124891/1000000)⟩, ⟨367, true, (134947/1000000)⟩, ⟨67, true, (97039/1000000)⟩, ⟨467, true, (49991/500000)⟩, ⟨569, true, (139357/1000000)⟩, ⟨567, true, (128909/1000000)⟩, ⟨156, true, (105833/500000)⟩, ⟨457, true, (27337/200000)⟩, ⟨13, true, (4668/15625)⟩, ⟨146, true, (142553/1000000)⟩, ⟨56, true, (141473/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 19, 22, 26, 27, 28, 29, 31, 39, 41, 49, 51, 52, 53, 54, 56, 57, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 84, 85, 87, 88, 89, 92, 93, 94, 95, 98, 99] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [9, 14, 36], ⟨16, true, (142001/500000)⟩⟩, ⟨.polynomial 40, [7, 49, 45], ⟨235, true, (155159/500000)⟩⟩, ⟨.polynomial 41, [46, 15, 19], ⟨357, true, (44607/125000)⟩⟩, ⟨.polynomial 42, [47, 45, 19], ⟨359, true, (325357/1000000)⟩⟩, ⟨.polynomial 43, [47, 17, 40], ⟨136, true, (320947/1000000)⟩⟩, ⟨.polynomial 44, [20, 15, 39], ⟨478, true, (15637/50000)⟩⟩, ⟨.polynomial 7, [64, 9, 26, 4, 37], ⟨123, true, (22887/125000)⟩⟩, ⟨.polynomial 8, [63, 2, 27, 51, 30], ⟨36, true, (227737/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (227737/1000000)⟩, ⟨123, true, (22887/125000)⟩, ⟨478, true, (15637/50000)⟩, ⟨136, true, (320947/1000000)⟩, ⟨359, true, (325357/1000000)⟩, ⟨357, true, (44607/125000)⟩, ⟨235, true, (155159/500000)⟩, ⟨16, true, (142001/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [64, 51, 28, 5, 31], ⟨37, true, (178439/1000000)⟩⟩, ⟨.polynomial 46, [7, 4, 2, 53, 32], ⟨236, true, (2079/15625)⟩⟩, ⟨.polynomial 9, [56, 5, 14, 54, 33], ⟨346, true, (119479/1000000)⟩⟩, ⟨.polynomial 47, [31, 47, 10, 54, 22], ⟨17, true, (11847/125000)⟩⟩, ⟨.polynomial 48, [5, 20, 17, 55, 36], ⟨127, true, (25669/250000)⟩⟩, ⟨.polynomial 49, [17, 49, 56, 34, 24], ⟨147, true, (68501/500000)⟩⟩, ⟨.polynomial 13, [17, 50, 57, 32, 25], ⟨157, true, (76473/500000)⟩⟩, ⟨.polynomial 16, [10, 68, 51, 71, 58, 37, 45], ⟨367, true, (703/5000)⟩⟩]
def state9 : List Endpoint := [⟨367, true, (703/5000)⟩, ⟨157, true, (76473/500000)⟩, ⟨147, true, (68501/500000)⟩, ⟨127, true, (25669/250000)⟩, ⟨17, true, (11847/125000)⟩, ⟨346, true, (119479/1000000)⟩, ⟨236, true, (2079/15625)⟩, ⟨37, true, (178439/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [17, 60, 15, 62, 70, 19, 47], ⟨146, true, (1933/12500)⟩⟩, ⟨.polynomial 50, [19, 12, 66, 37, 71, 10, 41], ⟨26, true, (180593/1000000)⟩⟩, ⟨.polynomial 51, [73, 13, 58, 38, 72, 21, 42], ⟨56, true, (21577/125000)⟩⟩, ⟨.polynomial 52, [74, 62, 38, 39, 72, 23, 42], ⟨47, true, (139271/1000000)⟩⟩, ⟨.polynomial 26, [2, 74, 69], ⟨24, true, (366593/1000000)⟩⟩, ⟨.polynomial 27, [74, 9, 6], ⟨15, true, (170361/500000)⟩⟩, ⟨.polynomial 53, [10, 36, 58], ⟨16, true, (56963/200000)⟩⟩, ⟨.polynomial 28, [13, 71, 67], ⟨235, true, (19941/62500)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (19941/62500)⟩, ⟨16, true, (56963/200000)⟩, ⟨15, true, (170361/500000)⟩, ⟨24, true, (366593/1000000)⟩, ⟨47, true, (139271/1000000)⟩, ⟨56, true, (21577/125000)⟩, ⟨26, true, (180593/1000000)⟩, ⟨146, true, (1933/12500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [11, 36, 60], ⟨126, true, (320567/1000000)⟩⟩, ⟨.polynomial 55, [49, 68, 11], ⟨347, false, (646493/1000000)⟩⟩, ⟨.polynomial 29, [15, 10, 41], ⟨347, true, (360061/1000000)⟩⟩, ⟨.polynomial 56, [50, 70, 12], ⟨357, false, (630549/1000000)⟩⟩, ⟨.polynomial 30, [72, 12, 45], ⟨357, true, (362509/1000000)⟩⟩, ⟨.polynomial 31, [72, 13, 65], ⟨136, true, (1633/5000)⟩⟩, ⟨.polynomial 32, [8], ⟨13, true, (170361/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 20, 85, 23, 84, 2, 50], ⟨567, true, (135371/1000000)⟩⟩]
def state11 : List Endpoint := [⟨567, true, (135371/1000000)⟩, ⟨13, true, (170361/500000)⟩, ⟨136, true, (1633/5000)⟩, ⟨357, true, (362509/1000000)⟩, ⟨357, false, (630549/1000000)⟩, ⟨347, true, (360061/1000000)⟩, ⟨347, false, (646493/1000000)⟩, ⟨126, true, (320567/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [64, 21, 86, 24, 32, 28, 70], ⟨569, true, (37877/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 18, 21, 86, 15, 81, 8], ⟨267, true, (29073/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 19, 22, 87, 88, 74, 17], ⟨467, true, (20337/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [63, 79, 83, 25, 42, 26, 88], ⟨67, true, (1667/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [61, 71, 83, 23, 12, 39, 32], ⟨357, true, (97657/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 20, 7, 26, 95, 16, 94], ⟨26, true, (97473/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [62, 24, 81, 11, 96, 17, 95], ⟨27, true, (122029/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [13, 4, 23, 28, 42, 80, 24], ⟨156, true, (44829/200000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (44829/200000)⟩, ⟨27, true, (122029/1000000)⟩, ⟨26, true, (97473/500000)⟩, ⟨357, true, (97657/250000)⟩, ⟨67, true, (1667/15625)⟩, ⟨467, true, (20337/200000)⟩, ⟨267, true, (29073/200000)⟩, ⟨569, true, (37877/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨156, true, (44829/200000)⟩, ⟨27, true, (122029/1000000)⟩, ⟨26, true, (97473/500000)⟩, ⟨357, true, (97657/250000)⟩, ⟨67, true, (1667/15625)⟩, ⟨467, true, (20337/200000)⟩, ⟨267, true, (29073/200000)⟩, ⟨569, true, (37877/250000)⟩, ⟨567, true, (135371/1000000)⟩, ⟨13, true, (170361/500000)⟩, ⟨136, true, (1633/5000)⟩, ⟨357, false, (630549/1000000)⟩, ⟨235, true, (19941/62500)⟩, ⟨16, true, (56963/200000)⟩, ⟨47, true, (139271/1000000)⟩, ⟨56, true, (21577/125000)⟩, ⟨146, true, (1933/12500)⟩, ⟨367, true, (703/5000)⟩, ⟨157, true, (76473/500000)⟩, ⟨123, true, (22887/125000)⟩, ⟨478, true, (15637/50000)⟩, ⟨359, true, (325357/1000000)⟩, ⟨135, true, (728759/1000000)⟩, ⟨134, true, (87479/125000)⟩, ⟨457, true, (27337/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 20, 21, 23, 24, 25, 33, 34, 36, 43, 44, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [25, 0, 10, 46, 57, 9], ⟨36, true, (235643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [26, 1, 11, 47, 13, 20], ⟨236, true, (69157/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [27, 2, 12, 48, 27], ⟨136, false, (11187/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [28, 21, 48, 6, 60, 12], ⟨37, true, (41731/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [15, 12, 21, 50, 51, 45, 24], ⟨468, true, (125409/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [2, 43, 22, 50, 14, 18], ⟨17, true, (26001/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [3, 44, 23, 51, 29, 22], ⟨147, true, (35517/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [4, 45, 24, 52, 29, 7], ⟨157, true, (79217/500000)⟩⟩]
def state13 : List Endpoint := [⟨157, true, (79217/500000)⟩, ⟨147, true, (35517/250000)⟩, ⟨17, true, (26001/250000)⟩, ⟨468, true, (125409/1000000)⟩, ⟨37, true, (41731/200000)⟩, ⟨136, false, (11187/20000)⟩, ⟨236, true, (69157/500000)⟩, ⟨36, true, (235643/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [5, 46, 25, 53, 29, 47, 15], ⟨579, true, (1767/12500)⟩⟩, ⟨.polynomial 33, [14, 47], ⟨124, true, (140307/200000)⟩⟩, ⟨.polynomial 34, [15, 48], ⟨134, true, (140307/200000)⟩⟩, ⟨.polynomial 35, [19, 49], ⟨135, true, (735221/1000000)⟩⟩, ⟨.polynomial 36, [14, 68, 63], ⟨24, true, (190473/500000)⟩⟩, ⟨.polynomial 37, [27, 7, 6], ⟨14, true, (385343/1000000)⟩⟩, ⟨.polynomial 57, [69, 8, 6], ⟨15, true, (177719/500000)⟩⟩, ⟨.polynomial 38, [70, 69, 6], ⟨59, true, (1023/3125)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (1023/3125)⟩, ⟨15, true, (177719/500000)⟩, ⟨14, true, (385343/1000000)⟩, ⟨24, true, (190473/500000)⟩, ⟨135, true, (735221/1000000)⟩, ⟨134, true, (140307/200000)⟩, ⟨124, true, (140307/200000)⟩, ⟨579, true, (1767/12500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [10, 20, 54], ⟨16, true, (75923/250000)⟩⟩, ⟨.polynomial 40, [15, 67, 63], ⟨235, true, (162157/500000)⟩⟩, ⟨.polynomial 42, [64, 62, 25], ⟨359, true, (84377/250000)⟩⟩, ⟨.polynomial 44, [24, 14, 55], ⟨478, true, (160047/500000)⟩⟩, ⟨.polynomial 7, [79, 8, 29, 2, 53], ⟨123, true, (204081/1000000)⟩⟩, ⟨.polynomial 46, [3, 31, 0, 67, 46], ⟨236, true, (57/400)⟩⟩, ⟨.polynomial 9, [70, 32, 11, 68, 47], ⟨346, true, (15057/125000)⟩⟩, ⟨.polynomial 58, [10, 66, 9, 75, 52], ⟨45, true, (88169/500000)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (88169/500000)⟩, ⟨346, true, (15057/125000)⟩, ⟨236, true, (57/400)⟩, ⟨123, true, (204081/1000000)⟩, ⟨478, true, (160047/500000)⟩, ⟨359, true, (84377/250000)⟩, ⟨235, true, (162157/500000)⟩, ⟨16, true, (75923/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [33, 62, 7, 69, 21], ⟨17, true, (107143/1000000)⟩⟩, ⟨.polynomial 48, [4, 18, 15, 70, 51], ⟨127, true, (53757/500000)⟩⟩, ⟨.polynomial 49, [15, 64, 71, 42, 23], ⟨147, true, (142351/1000000)⟩⟩, ⟨.polynomial 13, [15, 65, 72, 27, 24], ⟨157, true, (39877/250000)⟩⟩, ⟨.polynomial 16, [38, 83, 66, 85, 73, 43, 60], ⟨367, true, (29157/200000)⟩⟩, ⟨.polynomial 50, [16, 39, 80, 38, 85, 8, 55], ⟨26, true, (99877/500000)⟩⟩, ⟨.polynomial 51, [6, 40, 72, 39, 86, 18, 56], ⟨56, true, (179869/1000000)⟩⟩, ⟨.polynomial 52, [7, 76, 55, 40, 86, 20, 56], ⟨47, true, (3657/25000)⟩⟩]
def state16 : List Endpoint := [⟨47, true, (3657/25000)⟩, ⟨56, true, (179869/1000000)⟩, ⟨26, true, (99877/500000)⟩, ⟨367, true, (29157/200000)⟩, ⟨157, true, (39877/250000)⟩, ⟨147, true, (142351/1000000)⟩, ⟨127, true, (53757/500000)⟩, ⟨17, true, (107143/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 59, [20, 88, 17, 9, 41, 74, 65], ⟨146, true, (16301/100000)⟩⟩, ⟨.polynomial 26, [3, 89, 84], ⟨24, true, (192877/500000)⟩⟩, ⟨.polynomial 27, [89, 9, 6], ⟨15, true, (359651/1000000)⟩⟩, ⟨.polynomial 53, [10, 39, 73], ⟨16, true, (306831/1000000)⟩⟩, ⟨.polynomial 28, [14, 86, 82], ⟨235, true, (657/2000)⟩⟩, ⟨.polynomial 54, [11, 43, 75], ⟨126, true, (345879/1000000)⟩⟩, ⟨.polynomial 55, [64, 83, 11], ⟨347, false, (80143/125000)⟩⟩, ⟨.polynomial 29, [16, 10, 44], ⟨347, true, (183963/500000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (183963/500000)⟩, ⟨347, false, (80143/125000)⟩, ⟨126, true, (345879/1000000)⟩, ⟨235, true, (657/2000)⟩, ⟨16, true, (306831/1000000)⟩, ⟨15, true, (359651/1000000)⟩, ⟨24, true, (192877/500000)⟩, ⟨146, true, (16301/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨347, true, (183963/500000)⟩, ⟨347, false, (80143/125000)⟩, ⟨126, true, (345879/1000000)⟩, ⟨235, true, (657/2000)⟩, ⟨16, true, (306831/1000000)⟩, ⟨15, true, (359651/1000000)⟩, ⟨24, true, (192877/500000)⟩, ⟨146, true, (16301/100000)⟩, ⟨47, true, (3657/25000)⟩, ⟨56, true, (179869/1000000)⟩, ⟨26, true, (99877/500000)⟩, ⟨367, true, (29157/200000)⟩, ⟨157, true, (39877/250000)⟩, ⟨147, true, (142351/1000000)⟩, ⟨127, true, (53757/500000)⟩, ⟨17, true, (107143/1000000)⟩, ⟨45, true, (88169/500000)⟩, ⟨346, true, (15057/125000)⟩, ⟨236, true, (57/400)⟩, ⟨123, true, (204081/1000000)⟩, ⟨478, true, (160047/500000)⟩, ⟨359, true, (84377/250000)⟩, ⟨59, true, (1023/3125)⟩, ⟨135, true, (735221/1000000)⟩, ⟨134, true, (140307/200000)⟩, ⟨37, true, (41731/200000)⟩, ⟨36, true, (235643/1000000)⟩, ⟨27, true, (122029/1000000)⟩, ⟨357, true, (97657/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 28, 29, 36, 39, 41, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [29, 49, 12], ⟨357, false, (623987/1000000)⟩⟩, ⟨.polynomial 31, [50, 12, 43], ⟨136, true, (66357/200000)⟩⟩, ⟨.polynomial 32, [7], ⟨13, true, (359651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [42, 56, 61, 30, 19, 59, 47], ⟨457, true, (68561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [42, 21, 64, 30, 63, 32, 0], ⟨567, true, (69539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [43, 22, 65, 31, 27, 26, 49], ⟨569, true, (154681/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [42, 18, 21, 65, 16, 60, 8], ⟨267, true, (77217/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [43, 19, 22, 66, 67, 53, 14], ⟨467, true, (20573/200000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (20573/200000)⟩, ⟨267, true, (77217/500000)⟩, ⟨569, true, (154681/1000000)⟩, ⟨567, true, (69539/500000)⟩, ⟨457, true, (68561/500000)⟩, ⟨13, true, (359651/1000000)⟩, ⟨136, true, (66357/200000)⟩, ⟨357, false, (623987/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [42, 58, 62, 26, 35, 33, 67], ⟨67, true, (110869/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [40, 50, 62, 23, 12, 32, 30], ⟨357, true, (200077/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [40, 17, 8, 27, 73, 16, 72], ⟨26, true, (101909/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [41, 24, 60, 11, 74, 17, 73], ⟨27, true, (62031/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [13, 4, 23, 29, 35, 59, 24], ⟨156, true, (228413/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [42, 0, 11, 63, 74, 10], ⟨36, true, (240819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [43, 1, 12, 64, 17, 33], ⟨236, true, (146003/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [44, 2, 13, 65, 44], ⟨136, false, (277541/500000)⟩⟩]
def state19 : List Endpoint := [⟨136, false, (277541/500000)⟩, ⟨236, true, (146003/1000000)⟩, ⟨36, true, (240819/1000000)⟩, ⟨156, true, (228413/1000000)⟩, ⟨27, true, (62031/500000)⟩, ⟨26, true, (101909/500000)⟩, ⟨357, true, (200077/500000)⟩, ⟨67, true, (110869/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [45, 28, 65, 6, 77, 13], ⟨37, true, (221/1000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [16, 12, 28, 67, 68, 62, 37], ⟨468, true, (63423/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [2, 60, 29, 67, 15, 22], ⟨17, true, (6979/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [3, 61, 30, 68, 43, 26], ⟨147, true, (9053/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [4, 62, 31, 69, 43, 7], ⟨157, true, (161449/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [5, 63, 32, 70, 42, 64, 15], ⟨579, true, (144299/1000000)⟩⟩, ⟨.polynomial 33, [14, 64], ⟨124, true, (140543/200000)⟩⟩, ⟨.polynomial 34, [15, 65], ⟨134, true, (140543/200000)⟩⟩]
def state20 : List Endpoint := [⟨134, true, (140543/200000)⟩, ⟨124, true, (140543/200000)⟩, ⟨579, true, (144299/1000000)⟩, ⟨157, true, (161449/1000000)⟩, ⟨147, true, (9053/62500)⟩, ⟨17, true, (6979/62500)⟩, ⟨468, true, (63423/500000)⟩, ⟨37, true, (221/1000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 35, [19, 66], ⟨135, true, (46183/62500)⟩⟩, ⟨.polynomial 36, [14, 85, 80], ⟨24, true, (194909/500000)⟩⟩, ⟨.polynomial 37, [34, 7, 6], ⟨14, true, (50349/125000)⟩⟩, ⟨.polynomial 57, [86, 8, 6], ⟨15, true, (366113/1000000)⟩⟩, ⟨.polynomial 38, [87, 86, 6], ⟨59, true, (330299/1000000)⟩⟩, ⟨.polynomial 39, [10, 20, 71], ⟨16, true, (315533/1000000)⟩⟩, ⟨.polynomial 40, [15, 84, 80], ⟨235, true, (332003/1000000)⟩⟩, ⟨.polynomial 42, [81, 79, 25], ⟨359, true, (340681/1000000)⟩⟩]
def state21 : List Endpoint := [⟨359, true, (340681/1000000)⟩, ⟨235, true, (332003/1000000)⟩, ⟨16, true, (315533/1000000)⟩, ⟨59, true, (330299/1000000)⟩, ⟨15, true, (366113/1000000)⟩, ⟨14, true, (50349/125000)⟩, ⟨24, true, (194909/500000)⟩, ⟨135, true, (46183/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨359, true, (340681/1000000)⟩, ⟨235, true, (332003/1000000)⟩, ⟨16, true, (315533/1000000)⟩, ⟨59, true, (330299/1000000)⟩, ⟨15, true, (366113/1000000)⟩, ⟨14, true, (50349/125000)⟩, ⟨24, true, (194909/500000)⟩, ⟨135, true, (46183/62500)⟩, ⟨134, true, (140543/200000)⟩, ⟨124, true, (140543/200000)⟩, ⟨147, true, (9053/62500)⟩, ⟨468, true, (63423/500000)⟩, ⟨37, true, (221/1000)⟩, ⟨136, false, (277541/500000)⟩, ⟨36, true, (240819/1000000)⟩, ⟨156, true, (228413/1000000)⟩, ⟨27, true, (62031/500000)⟩, ⟨357, true, (200077/500000)⟩, ⟨467, true, (20573/200000)⟩, ⟨267, true, (77217/500000)⟩, ⟨567, true, (69539/500000)⟩, ⟨457, true, (68561/500000)⟩, ⟨13, true, (359651/1000000)⟩, ⟨136, true, (66357/200000)⟩, ⟨146, true, (16301/100000)⟩, ⟨56, true, (179869/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 28, 29, 30, 39, 41, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [18, 11, 37], ⟨478, true, (322711/1000000)⟩⟩, ⟨.polynomial 7, [61, 8, 23, 2, 35], ⟨123, true, (107317/500000)⟩⟩, ⟨.polynomial 46, [3, 25, 0, 49, 28], ⟨236, true, (4639/31250)⟩⟩, ⟨.polynomial 9, [52, 26, 11, 50, 29], ⟨346, true, (3791/31250)⟩⟩, ⟨.polynomial 58, [10, 48, 9, 57, 34], ⟨45, true, (183143/1000000)⟩⟩, ⟨.polynomial 47, [27, 44, 7, 51, 18], ⟨17, true, (56561/500000)⟩⟩, ⟨.polynomial 48, [4, 16, 15, 52, 33], ⟨127, true, (110031/1000000)⟩⟩, ⟨.polynomial 49, [15, 46, 53, 31, 20], ⟨147, true, (72523/500000)⟩⟩]
def state22 : List Endpoint := [⟨147, true, (72523/500000)⟩, ⟨127, true, (110031/1000000)⟩, ⟨17, true, (56561/500000)⟩, ⟨45, true, (183143/1000000)⟩, ⟨346, true, (3791/31250)⟩, ⟨236, true, (4639/31250)⟩, ⟨123, true, (107317/500000)⟩, ⟨478, true, (322711/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [15, 47, 54, 23, 21], ⟨157, true, (162071/1000000)⟩⟩, ⟨.polynomial 16, [32, 65, 48, 67, 55, 34, 42], ⟨367, true, (73769/500000)⟩⟩, ⟨.polynomial 50, [16, 33, 62, 32, 67, 8, 37], ⟨26, true, (104247/500000)⟩⟩, ⟨.polynomial 51, [6, 34, 54, 33, 68, 18, 38], ⟨56, true, (18589/100000)⟩⟩, ⟨.polynomial 52, [7, 58, 33, 34, 68, 20, 38], ⟨47, true, (75129/500000)⟩⟩, ⟨.polynomial 60, [1, 59, 33, 35, 69, 36, 39], ⟨67, true, (22399/200000)⟩⟩, ⟨.polynomial 59, [21, 71, 18, 10, 36, 57, 48], ⟨146, true, (41809/250000)⟩⟩, ⟨.polynomial 26, [4, 72, 67], ⟨24, true, (197247/500000)⟩⟩]
def state23 : List Endpoint := [⟨24, true, (197247/500000)⟩, ⟨146, true, (41809/250000)⟩, ⟨67, true, (22399/200000)⟩, ⟨47, true, (75129/500000)⟩, ⟨56, true, (18589/100000)⟩, ⟨26, true, (104247/500000)⟩, ⟨367, true, (73769/500000)⟩, ⟨157, true, (162071/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [72, 10, 7], ⟨15, true, (368193/1000000)⟩⟩, ⟨.polynomial 53, [11, 3, 56], ⟨16, true, (318117/1000000)⟩⟩, ⟨.polynomial 28, [15, 69, 65], ⟨235, true, (20903/62500)⟩⟩, ⟨.polynomial 54, [12, 38, 58], ⟨126, true, (71493/200000)⟩⟩, ⟨.polynomial 55, [47, 66, 12], ⟨347, false, (638449/1000000)⟩⟩, ⟨.polynomial 29, [17, 11, 39], ⟨347, true, (74343/200000)⟩⟩, ⟨.polynomial 56, [48, 68, 13], ⟨357, false, (38839/62500)⟩⟩, ⟨.polynomial 31, [69, 13, 62], ⟨136, true, (166769/500000)⟩⟩]
def state24 : List Endpoint := [⟨136, true, (166769/500000)⟩, ⟨357, false, (38839/62500)⟩, ⟨347, true, (74343/200000)⟩, ⟨347, false, (638449/1000000)⟩, ⟨126, true, (71493/200000)⟩, ⟨235, true, (20903/62500)⟩, ⟨16, true, (318117/1000000)⟩, ⟨15, true, (368193/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [7], ⟨13, true, (368193/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [61, 75, 80, 41, 20, 78, 66], ⟨457, true, (138237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [61, 22, 83, 40, 82, 43, 0], ⟨567, true, (8797/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [62, 23, 84, 41, 30, 27, 68], ⟨569, true, (2433/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 19, 22, 84, 17, 79, 8], ⟨267, true, (158627/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 20, 23, 85, 86, 72, 14], ⟨467, true, (5173/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [61, 77, 81, 27, 46, 42, 86], ⟨67, true, (22529/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [59, 69, 81, 24, 12, 38, 31], ⟨357, true, (81039/200000)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (81039/200000)⟩, ⟨67, true, (22529/200000)⟩, ⟨467, true, (5173/50000)⟩, ⟨267, true, (158627/1000000)⟩, ⟨569, true, (2433/15625)⟩, ⟨567, true, (8797/62500)⟩, ⟨457, true, (138237/1000000)⟩, ⟨13, true, (368193/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [59, 24, 78, 10, 92, 16, 91], ⟨27, true, (124989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [12, 3, 23, 29, 40, 77, 24], ⟨156, true, (115281/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [60, 0, 10, 81, 92, 9], ⟨36, true, (60699/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [61, 1, 11, 82, 16, 33], ⟨236, true, (150043/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [62, 2, 12, 83, 62], ⟨136, false, (552933/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 10, 27, 84, 85, 79, 36], ⟨468, true, (127377/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 77, 28, 84, 13, 20], ⟨17, true, (115433/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [2, 78, 29, 85, 47, 24], ⟨147, true, (1829/12500)⟩⟩]
def state26 : List Endpoint := [⟨147, true, (1829/12500)⟩, ⟨17, true, (115433/1000000)⟩, ⟨468, true, (127377/1000000)⟩, ⟨136, false, (552933/1000000)⟩, ⟨236, true, (150043/1000000)⟩, ⟨36, true, (60699/250000)⟩, ⟨156, true, (115281/500000)⟩, ⟨27, true, (124989/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨147, true, (1829/12500)⟩, ⟨17, true, (115433/1000000)⟩, ⟨468, true, (127377/1000000)⟩, ⟨136, false, (552933/1000000)⟩, ⟨236, true, (150043/1000000)⟩, ⟨36, true, (60699/250000)⟩, ⟨156, true, (115281/500000)⟩, ⟨27, true, (124989/1000000)⟩, ⟨357, true, (81039/200000)⟩, ⟨67, true, (22529/200000)⟩, ⟨467, true, (5173/50000)⟩, ⟨267, true, (158627/1000000)⟩, ⟨569, true, (2433/15625)⟩, ⟨567, true, (8797/62500)⟩, ⟨457, true, (138237/1000000)⟩, ⟨13, true, (368193/1000000)⟩, ⟨136, true, (166769/500000)⟩, ⟨24, true, (197247/500000)⟩, ⟨146, true, (41809/250000)⟩, ⟨47, true, (75129/500000)⟩, ⟨56, true, (18589/100000)⟩, ⟨367, true, (73769/500000)⟩, ⟨359, true, (340681/1000000)⟩, ⟨135, true, (46183/62500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 25, 27, 28, 30, 40, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [3, 37, 21, 44, 23, 6], ⟨157, true, (81531/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [4, 38, 22, 45, 23, 39, 13], ⟨579, true, (72603/500000)⟩⟩, ⟨.polynomial 33, [12, 39], ⟨124, true, (70331/100000)⟩⟩, ⟨.polynomial 34, [13, 40], ⟨134, true, (70331/100000)⟩⟩, ⟨.polynomial 35, [17, 41], ⟨135, true, (370301/500000)⟩⟩, ⟨.polynomial 37, [24, 6, 5], ⟨14, true, (412011/1000000)⟩⟩, ⟨.polynomial 57, [60, 7, 5], ⟨15, true, (74299/200000)⟩⟩, ⟨.polynomial 38, [61, 60, 5], ⟨59, true, (165603/500000)⟩⟩]
def state27 : List Endpoint := [⟨59, true, (165603/500000)⟩, ⟨15, true, (74299/200000)⟩, ⟨14, true, (412011/1000000)⟩, ⟨135, true, (370301/500000)⟩, ⟨134, true, (70331/100000)⟩, ⟨124, true, (70331/100000)⟩, ⟨579, true, (72603/500000)⟩, ⟨157, true, (81531/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [9, 17, 45], ⟨16, true, (160539/500000)⟩⟩, ⟨.polynomial 40, [13, 58, 54], ⟨235, true, (336043/1000000)⟩⟩, ⟨.polynomial 42, [55, 53, 22], ⟨359, true, (21357/62500)⟩⟩, ⟨.polynomial 44, [21, 13, 46], ⟨478, true, (323837/1000000)⟩⟩, ⟨.polynomial 7, [70, 7, 27, 2, 44], ⟨123, true, (6867/31250)⟩⟩, ⟨.polynomial 46, [3, 29, 0, 58, 37], ⟨236, true, (18899/125000)⟩⟩, ⟨.polynomial 9, [61, 30, 10, 59, 38], ⟨346, true, (60811/500000)⟩⟩, ⟨.polynomial 58, [32, 57, 9, 66, 43], ⟨45, true, (11671/62500)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (11671/62500)⟩, ⟨346, true, (60811/500000)⟩, ⟨236, true, (18899/125000)⟩, ⟨123, true, (6867/31250)⟩, ⟨478, true, (323837/1000000)⟩, ⟨359, true, (21357/62500)⟩, ⟨235, true, (336043/1000000)⟩, ⟨16, true, (160539/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [31, 53, 7, 60, 19], ⟨17, true, (115931/1000000)⟩⟩, ⟨.polynomial 48, [4, 17, 14, 61, 42], ⟨127, true, (111307/1000000)⟩⟩, ⟨.polynomial 49, [14, 55, 62, 36, 21], ⟨147, true, (7321/50000)⟩⟩, ⟨.polynomial 13, [14, 56, 63, 25, 22], ⟨157, true, (163343/1000000)⟩⟩, ⟨.polynomial 16, [36, 74, 57, 76, 64, 40, 51], ⟨367, true, (148633/1000000)⟩⟩, ⟨.polynomial 50, [38, 37, 71, 36, 76, 8, 46], ⟨26, true, (106251/500000)⟩⟩, ⟨.polynomial 51, [6, 38, 63, 37, 77, 17, 47], ⟨56, true, (47177/250000)⟩⟩, ⟨.polynomial 52, [7, 67, 37, 38, 77, 19, 47], ⟨47, true, (152507/1000000)⟩⟩]
def state29 : List Endpoint := [⟨47, true, (152507/1000000)⟩, ⟨56, true, (47177/250000)⟩, ⟨26, true, (106251/500000)⟩, ⟨367, true, (148633/1000000)⟩, ⟨157, true, (163343/1000000)⟩, ⟨147, true, (7321/50000)⟩, ⟨127, true, (111307/1000000)⟩, ⟨17, true, (115931/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 60, [1, 68, 37, 39, 78, 40, 48], ⟨67, true, (114539/1000000)⟩⟩, ⟨.polynomial 59, [20, 80, 18, 10, 40, 66, 57], ⟨146, true, (42299/250000)⟩⟩, ⟨.polynomial 26, [4, 81, 76], ⟨24, true, (199251/500000)⟩⟩, ⟨.polynomial 27, [81, 10, 7], ⟨15, true, (186137/500000)⟩⟩, ⟨.polynomial 53, [11, 3, 65], ⟨16, true, (32347/100000)⟩⟩, ⟨.polynomial 28, [15, 78, 74], ⟨235, true, (42149/125000)⟩⟩, ⟨.polynomial 54, [12, 41, 67], ⟨126, true, (181467/500000)⟩⟩, ⟨.polynomial 55, [56, 75, 12], ⟨347, false, (25483/40000)⟩⟩]
def state30 : List Endpoint := [⟨347, false, (25483/40000)⟩, ⟨126, true, (181467/500000)⟩, ⟨235, true, (42149/125000)⟩, ⟨16, true, (32347/100000)⟩, ⟨15, true, (186137/500000)⟩, ⟨24, true, (199251/500000)⟩, ⟨146, true, (42299/250000)⟩, ⟨67, true, (114539/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 29, [17, 11, 42], ⟨347, true, (74743/200000)⟩⟩, ⟨.polynomial 56, [57, 77, 13], ⟨357, false, (77519/125000)⟩⟩, ⟨.polynomial 31, [78, 13, 71], ⟨136, true, (334633/1000000)⟩⟩, ⟨.polynomial 32, [7], ⟨13, true, (186137/500000)⟩⟩, ⟨.polynomial 61, [32], ⟨145, false, (29669/100000)⟩⟩, ⟨.polynomial 62, [32], ⟨345, false, (129699/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [72, 86, 91, 45, 22, 89, 77], ⟨457, true, (69413/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [72, 24, 94, 44, 93, 47, 0], ⟨567, true, (141601/1000000)⟩⟩]
def state31 : List Endpoint := [⟨567, true, (141601/1000000)⟩, ⟨457, true, (69413/500000)⟩, ⟨345, false, (129699/500000)⟩, ⟨145, false, (29669/100000)⟩, ⟨13, true, (186137/500000)⟩, ⟨136, true, (334633/1000000)⟩, ⟨357, false, (77519/125000)⟩, ⟨347, true, (74743/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨567, true, (141601/1000000)⟩, ⟨457, true, (69413/500000)⟩, ⟨345, false, (129699/500000)⟩, ⟨145, false, (29669/100000)⟩, ⟨13, true, (186137/500000)⟩, ⟨136, true, (334633/1000000)⟩, ⟨357, false, (77519/125000)⟩, ⟨347, true, (74743/200000)⟩, ⟨347, false, (25483/40000)⟩, ⟨126, true, (181467/500000)⟩, ⟨235, true, (42149/125000)⟩, ⟨16, true, (32347/100000)⟩, ⟨24, true, (199251/500000)⟩, ⟨146, true, (42299/250000)⟩, ⟨67, true, (114539/1000000)⟩, ⟨47, true, (152507/1000000)⟩, ⟨56, true, (47177/250000)⟩, ⟨26, true, (106251/500000)⟩, ⟨367, true, (148633/1000000)⟩, ⟨157, true, (163343/1000000)⟩, ⟨147, true, (7321/50000)⟩, ⟨127, true, (111307/1000000)⟩, ⟨17, true, (115931/1000000)⟩, ⟨346, true, (60811/500000)⟩, ⟨123, true, (6867/31250)⟩, ⟨478, true, (323837/1000000)⟩, ⟨359, true, (21357/62500)⟩, ⟨59, true, (165603/500000)⟩, ⟨135, true, (370301/500000)⟩, ⟨134, true, (70331/100000)⟩, ⟨36, true, (60699/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 32, 35, 36, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [40, 23, 62, 30, 27, 26, 46], ⟨569, true, (156051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [39, 20, 23, 62, 18, 57, 10], ⟨267, true, (40153/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 21, 24, 63, 64, 50, 15], ⟨467, true, (12967/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [36, 46, 58, 24, 13, 31, 29], ⟨357, true, (203709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [36, 24, 55, 11, 69, 16, 68], ⟨27, true, (25083/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [13, 2, 23, 28, 33, 54, 24], ⟨156, true, (231593/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [37, 0, 11, 58, 69, 10], ⟨36, true, (121949/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [38, 1, 12, 59, 17, 31], ⟨236, true, (3041/20000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (3041/20000)⟩, ⟨36, true, (121949/500000)⟩, ⟨156, true, (231593/1000000)⟩, ⟨27, true, (25083/200000)⟩, ⟨357, true, (203709/500000)⟩, ⟨467, true, (12967/125000)⟩, ⟨267, true, (40153/250000)⟩, ⟨569, true, (156051/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [39, 2, 13, 60, 39], ⟨136, false, (275951/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [15, 9, 27, 61, 62, 56, 34], ⟨468, true, (127617/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 54, 28, 61, 14, 21], ⟨17, true, (58619/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [2, 55, 29, 62, 40, 24], ⟨147, true, (9189/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [3, 56, 30, 63, 40, 6], ⟨157, true, (81911/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [4, 57, 31, 64, 39, 58, 12], ⟨579, true, (72767/500000)⟩⟩, ⟨.polynomial 33, [11, 58], ⟨124, true, (351793/500000)⟩⟩, ⟨.polynomial 34, [12, 59], ⟨134, true, (351793/500000)⟩⟩]
def state33 : List Endpoint := [⟨134, true, (351793/500000)⟩, ⟨124, true, (351793/500000)⟩, ⟨579, true, (72767/500000)⟩, ⟨157, true, (81911/500000)⟩, ⟨147, true, (9189/62500)⟩, ⟨17, true, (58619/500000)⟩, ⟨468, true, (127617/1000000)⟩, ⟨136, false, (275951/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [16, 60], ⟨135, true, (741451/1000000)⟩⟩, ⟨.polynomial 37, [32, 6, 5], ⟨14, true, (416769/1000000)⟩⟩, ⟨.polynomial 57, [79, 7, 5], ⟨15, true, (18703/50000)⟩⟩, ⟨.polynomial 38, [80, 79, 5], ⟨59, true, (165767/500000)⟩⟩, ⟨.polynomial 39, [9, 34, 64], ⟨16, true, (324777/1000000)⟩⟩, ⟨.polynomial 40, [13, 77, 73], ⟨235, true, (6761/20000)⟩⟩, ⟨.polynomial 42, [74, 72, 21], ⟨359, true, (342051/1000000)⟩⟩, ⟨.polynomial 44, [20, 13, 65], ⟨478, true, (324353/1000000)⟩⟩]
def state34 : List Endpoint := [⟨478, true, (324353/1000000)⟩, ⟨359, true, (342051/1000000)⟩, ⟨235, true, (6761/20000)⟩, ⟨16, true, (324777/1000000)⟩, ⟨59, true, (165767/500000)⟩, ⟨15, true, (18703/50000)⟩, ⟨14, true, (416769/1000000)⟩, ⟨135, true, (741451/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 7, [89, 7, 28, 2, 63], ⟨123, true, (222251/1000000)⟩⟩, ⟨.polynomial 46, [3, 30, 0, 77, 56], ⟨236, true, (38161/250000)⟩⟩, ⟨.polynomial 9, [80, 31, 10, 78, 57], ⟨346, true, (60903/500000)⟩⟩, ⟨.polynomial 58, [39, 76, 9, 85, 62], ⟨45, true, (37763/200000)⟩⟩, ⟨.polynomial 63, [64, 31, 62, 30, 11], ⟨245, false, (148737/250000)⟩⟩, ⟨.polynomial 47, [33, 73, 8, 80, 20], ⟨17, true, (58729/500000)⟩⟩, ⟨.polynomial 48, [5, 18, 15, 81, 62], ⟨127, true, (55967/500000)⟩⟩, ⟨.polynomial 49, [15, 75, 82, 44, 22], ⟨147, true, (14707/100000)⟩⟩]
def state35 : List Endpoint := [⟨147, true, (14707/100000)⟩, ⟨127, true, (55967/500000)⟩, ⟨17, true, (58729/500000)⟩, ⟨245, false, (148737/250000)⟩, ⟨45, true, (37763/200000)⟩, ⟨346, true, (60903/500000)⟩, ⟨236, true, (38161/250000)⟩, ⟨123, true, (222251/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨147, true, (14707/100000)⟩, ⟨127, true, (55967/500000)⟩, ⟨17, true, (58729/500000)⟩, ⟨245, false, (148737/250000)⟩, ⟨45, true, (37763/200000)⟩, ⟨346, true, (60903/500000)⟩, ⟨236, true, (38161/250000)⟩, ⟨123, true, (222251/1000000)⟩, ⟨478, true, (324353/1000000)⟩, ⟨359, true, (342051/1000000)⟩, ⟨59, true, (165767/500000)⟩, ⟨15, true, (18703/50000)⟩, ⟨135, true, (741451/1000000)⟩, ⟨134, true, (351793/500000)⟩, ⟨136, false, (275951/500000)⟩, ⟨36, true, (121949/500000)⟩, ⟨156, true, (231593/1000000)⟩, ⟨27, true, (25083/200000)⟩, ⟨357, true, (203709/500000)⟩, ⟨467, true, (12967/125000)⟩, ⟨267, true, (40153/250000)⟩, ⟨567, true, (141601/1000000)⟩, ⟨457, true, (69413/500000)⟩, ⟨13, true, (186137/500000)⟩, ⟨136, true, (334633/1000000)⟩, ⟨24, true, (199251/500000)⟩, ⟨56, true, (47177/250000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 23, 25, 26, 27, 28, 29, 30, 32, 33, 36, 37, 44, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 13, [12, 40, 47, 16, 14], ⟨157, true, (32793/200000)⟩⟩, ⟨.polynomial 16, [25, 58, 41, 60, 48, 27, 35], ⟨367, true, (2331/15625)⟩⟩, ⟨.polynomial 50, [27, 26, 55, 25, 60, 9, 30], ⟨26, true, (26903/125000)⟩⟩, ⟨.polynomial 51, [7, 27, 47, 26, 61, 15, 31], ⟨56, true, (95129/500000)⟩⟩, ⟨.polynomial 52, [8, 51, 26, 27, 61, 17, 31], ⟨47, true, (153651/1000000)⟩⟩, ⟨.polynomial 60, [1, 52, 26, 28, 62, 29, 32], ⟨67, true, (23167/200000)⟩⟩, ⟨.polynomial 59, [18, 64, 17, 11, 29, 50, 41], ⟨146, true, (85077/500000)⟩⟩, ⟨.polynomial 26, [4, 65, 60], ⟨24, true, (50153/125000)⟩⟩]
def state36 : List Endpoint := [⟨24, true, (50153/125000)⟩, ⟨146, true, (85077/500000)⟩, ⟨67, true, (23167/200000)⟩, ⟨47, true, (153651/1000000)⟩, ⟨56, true, (95129/500000)⟩, ⟨26, true, (26903/125000)⟩, ⟨367, true, (2331/15625)⟩, ⟨157, true, (32793/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 27, [65, 10, 7], ⟨15, true, (374423/1000000)⟩⟩, ⟨.polynomial 53, [11, 3, 49], ⟨16, true, (326293/1000000)⟩⟩, ⟨.polynomial 28, [16, 62, 58], ⟨235, true, (84661/250000)⟩⟩, ⟨.polynomial 54, [12, 31, 51], ⟨126, true, (182773/500000)⟩⟩, ⟨.polynomial 55, [40, 59, 12], ⟨347, false, (25457/40000)⟩⟩, ⟨.polynomial 29, [18, 11, 32], ⟨347, true, (187363/500000)⟩⟩, ⟨.polynomial 56, [41, 61, 13], ⟨357, false, (61953/100000)⟩⟩, ⟨.polynomial 31, [62, 13, 55], ⟨136, true, (20949/62500)⟩⟩]
def state37 : List Endpoint := [⟨136, true, (20949/62500)⟩, ⟨357, false, (61953/100000)⟩, ⟨347, true, (187363/500000)⟩, ⟨347, false, (25457/40000)⟩, ⟨126, true, (182773/500000)⟩, ⟨235, true, (84661/250000)⟩, ⟨16, true, (326293/1000000)⟩, ⟨15, true, (374423/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [5, 19], ⟨234, true, (70849/500000)⟩⟩, ⟨.polynomial 32, [8], ⟨13, true, (374423/1000000)⟩⟩, ⟨.polynomial 61, [31], ⟨145, false, (148207/500000)⟩⟩, ⟨.polynomial 62, [31], ⟨345, false, (258549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [57, 71, 76, 37, 24, 74, 62], ⟨457, true, (69583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 26, 79, 36, 78, 39, 0], ⟨567, true, (35503/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [58, 27, 80, 37, 32, 31, 64], ⟨569, true, (15619/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 22, 25, 80, 20, 75, 11], ⟨267, true, (161769/1000000)⟩⟩]
def state38 : List Endpoint := [⟨267, true, (161769/1000000)⟩, ⟨569, true, (15619/100000)⟩, ⟨567, true, (35503/250000)⟩, ⟨457, true, (69583/500000)⟩, ⟨345, false, (258549/1000000)⟩, ⟨145, false, (148207/500000)⟩, ⟨13, true, (374423/1000000)⟩, ⟨234, true, (70849/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 23, 26, 81, 82, 68, 17], ⟨467, true, (103871/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [54, 64, 76, 26, 14, 37, 34], ⟨357, true, (408541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [54, 26, 73, 12, 87, 18, 86], ⟨27, true, (125703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [14, 2, 25, 32, 39, 72, 26], ⟨156, true, (29013/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [55, 0, 12, 76, 17, 35], ⟨236, true, (38271/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [56, 1, 13, 77, 56], ⟨136, false, (551391/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [15, 8, 28, 78, 79, 73, 38], ⟨468, true, (127729/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 71, 29, 78, 13, 21], ⟨17, true, (23637/200000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (23637/200000)⟩, ⟨468, true, (127729/1000000)⟩, ⟨136, false, (551391/1000000)⟩, ⟨236, true, (38271/250000)⟩, ⟨156, true, (29013/125000)⟩, ⟨27, true, (125703/1000000)⟩, ⟨357, true, (408541/1000000)⟩, ⟨467, true, (103871/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨17, true, (23637/200000)⟩, ⟨468, true, (127729/1000000)⟩, ⟨136, false, (551391/1000000)⟩, ⟨236, true, (38271/250000)⟩, ⟨156, true, (29013/125000)⟩, ⟨27, true, (125703/1000000)⟩, ⟨357, true, (408541/1000000)⟩, ⟨467, true, (103871/1000000)⟩, ⟨267, true, (161769/1000000)⟩, ⟨569, true, (15619/100000)⟩, ⟨567, true, (35503/250000)⟩, ⟨457, true, (69583/500000)⟩, ⟨345, false, (258549/1000000)⟩, ⟨145, false, (148207/500000)⟩, ⟨13, true, (374423/1000000)⟩, ⟨234, true, (70849/500000)⟩, ⟨136, true, (20949/62500)⟩, ⟨24, true, (50153/125000)⟩, ⟨146, true, (85077/500000)⟩, ⟨67, true, (23167/200000)⟩, ⟨47, true, (153651/1000000)⟩, ⟨56, true, (95129/500000)⟩, ⟨367, true, (2331/15625)⟩, ⟨359, true, (342051/1000000)⟩, ⟨135, true, (741451/1000000)⟩, ⟨134, true, (351793/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 25, 26, 27, 28, 30, 41, 44, 45, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [2, 39, 22, 46, 25, 18], ⟨147, true, (18421/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [3, 40, 23, 47, 25, 5], ⟨157, true, (41051/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [4, 41, 24, 48, 25, 42, 11], ⟨579, true, (145663/1000000)⟩⟩, ⟨.polynomial 33, [10, 42], ⟨124, true, (703721/1000000)⟩⟩, ⟨.polynomial 34, [11, 43], ⟨134, true, (703721/1000000)⟩⟩, ⟨.polynomial 35, [15, 44], ⟨135, true, (370931/500000)⟩⟩, ⟨.polynomial 37, [26, 6, 5], ⟨14, true, (104801/250000)⟩⟩, ⟨.polynomial 57, [63, 7, 5], ⟨15, true, (375389/1000000)⟩⟩]
def state40 : List Endpoint := [⟨15, true, (375389/1000000)⟩, ⟨14, true, (104801/250000)⟩, ⟨135, true, (370931/500000)⟩, ⟨134, true, (703721/1000000)⟩, ⟨124, true, (703721/1000000)⟩, ⟨579, true, (145663/1000000)⟩, ⟨157, true, (41051/250000)⟩, ⟨147, true, (18421/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [64, 63, 5], ⟨59, true, (331663/1000000)⟩⟩, ⟨.polynomial 39, [9, 28, 48], ⟨16, true, (16351/50000)⟩⟩, ⟨.polynomial 40, [13, 61, 57], ⟨235, true, (84771/250000)⟩⟩, ⟨.polynomial 42, [58, 56, 20], ⟨359, true, (34219/100000)⟩⟩, ⟨.polynomial 44, [19, 13, 49], ⟨478, true, (1623/5000)⟩⟩, ⟨.polynomial 7, [73, 7, 27, 2, 47], ⟨123, true, (44713/200000)⟩⟩, ⟨.polynomial 46, [3, 30, 0, 61, 40], ⟨236, true, (153391/1000000)⟩⟩, ⟨.polynomial 9, [64, 31, 10, 62, 41], ⟨346, true, (60949/500000)⟩⟩]
def state41 : List Endpoint := [⟨346, true, (60949/500000)⟩, ⟨236, true, (153391/1000000)⟩, ⟨123, true, (44713/200000)⟩, ⟨478, true, (1623/5000)⟩, ⟨359, true, (34219/100000)⟩, ⟨235, true, (84771/250000)⟩, ⟨16, true, (16351/50000)⟩, ⟨59, true, (331663/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 58, [33, 60, 9, 69, 46], ⟨45, true, (94987/500000)⟩⟩, ⟨.polynomial 63, [48, 30, 46, 29, 11], ⟨245, false, (296689/500000)⟩⟩, ⟨.polynomial 47, [32, 57, 8, 64, 20], ⟨17, true, (29577/250000)⟩⟩, ⟨.polynomial 48, [5, 18, 15, 65, 46], ⟨127, true, (1754/15625)⟩⟩, ⟨.polynomial 49, [15, 59, 66, 38, 22], ⟨147, true, (147391/1000000)⟩⟩, ⟨.polynomial 13, [15, 60, 67, 25, 23], ⟨157, true, (164273/1000000)⟩⟩, ⟨.polynomial 16, [38, 78, 61, 80, 68, 43, 55], ⟨367, true, (3737/25000)⟩⟩, ⟨.polynomial 65, [37, 75, 39, 40, 13, 38, 53], ⟨36, true, (246029/1000000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (246029/1000000)⟩, ⟨367, true, (3737/25000)⟩, ⟨157, true, (164273/1000000)⟩, ⟨147, true, (147391/1000000)⟩, ⟨127, true, (1754/15625)⟩, ⟨17, true, (29577/250000)⟩, ⟨245, false, (296689/500000)⟩, ⟨45, true, (94987/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [41, 40, 76, 38, 81, 10, 51], ⟨26, true, (216883/1000000)⟩⟩, ⟨.polynomial 51, [8, 41, 68, 39, 82, 19, 52], ⟨56, true, (191091/1000000)⟩⟩, ⟨.polynomial 52, [9, 72, 37, 40, 82, 21, 52], ⟨47, true, (77137/500000)⟩⟩, ⟨.polynomial 60, [1, 73, 37, 41, 83, 43, 53], ⟨67, true, (23301/200000)⟩⟩, ⟨.polynomial 59, [22, 85, 20, 12, 42, 71, 62], ⟨146, true, (170649/1000000)⟩⟩, ⟨.polynomial 26, [4, 86, 81], ⟨24, true, (402883/1000000)⟩⟩, ⟨.polynomial 27, [86, 11, 8], ⟨15, true, (375581/1000000)⟩⟩, ⟨.polynomial 53, [12, 3, 70], ⟨16, true, (327813/1000000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (327813/1000000)⟩, ⟨15, true, (375581/1000000)⟩, ⟨24, true, (402883/1000000)⟩, ⟨146, true, (170649/1000000)⟩, ⟨67, true, (23301/200000)⟩, ⟨47, true, (77137/500000)⟩, ⟨56, true, (191091/1000000)⟩, ⟨26, true, (216883/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 28, [17, 83, 79], ⟨235, true, (339391/1000000)⟩⟩, ⟨.polynomial 54, [13, 41, 72], ⟨126, true, (14681/40000)⟩⟩, ⟨.polynomial 55, [61, 80, 13], ⟨347, false, (79513/125000)⟩⟩, ⟨.polynomial 29, [19, 12, 42], ⟨347, true, (375249/1000000)⟩⟩, ⟨.polynomial 56, [62, 82, 14], ⟨357, false, (309611/500000)⟩⟩, ⟨.polynomial 31, [83, 14, 76], ⟨136, true, (8387/25000)⟩⟩, ⟨.polynomial 64, [5, 20], ⟨234, true, (142531/1000000)⟩⟩, ⟨.polynomial 32, [8], ⟨13, true, (375581/1000000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (375581/1000000)⟩, ⟨234, true, (142531/1000000)⟩, ⟨136, true, (8387/25000)⟩, ⟨357, false, (309611/500000)⟩, ⟨347, true, (375249/1000000)⟩, ⟨347, false, (79513/125000)⟩, ⟨126, true, (14681/40000)⟩, ⟨235, true, (339391/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨13, true, (375581/1000000)⟩, ⟨234, true, (142531/1000000)⟩, ⟨136, true, (8387/25000)⟩, ⟨357, false, (309611/500000)⟩, ⟨347, true, (375249/1000000)⟩, ⟨347, false, (79513/125000)⟩, ⟨126, true, (14681/40000)⟩, ⟨235, true, (339391/1000000)⟩, ⟨16, true, (327813/1000000)⟩, ⟨24, true, (402883/1000000)⟩, ⟨146, true, (170649/1000000)⟩, ⟨67, true, (23301/200000)⟩, ⟨47, true, (77137/500000)⟩, ⟨56, true, (191091/1000000)⟩, ⟨26, true, (216883/1000000)⟩, ⟨36, true, (246029/1000000)⟩, ⟨367, true, (3737/25000)⟩, ⟨157, true, (164273/1000000)⟩, ⟨147, true, (147391/1000000)⟩, ⟨127, true, (1754/15625)⟩, ⟨17, true, (29577/250000)⟩, ⟨45, true, (94987/500000)⟩, ⟨346, true, (60949/500000)⟩, ⟨123, true, (44713/200000)⟩, ⟨478, true, (1623/5000)⟩, ⟨359, true, (34219/100000)⟩, ⟨59, true, (331663/1000000)⟩, ⟨135, true, (370931/500000)⟩, ⟨134, true, (703721/1000000)⟩, ⟨27, true, (125703/1000000)⟩, ⟨357, true, (408541/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 31, 34, 35, 45, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 61, [28], ⟨145, false, (296279/1000000)⟩⟩, ⟨.polynomial 62, [28], ⟨345, false, (129069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [43, 57, 62, 31, 23, 60, 48], ⟨457, true, (34839/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [43, 25, 65, 18, 64, 33, 0], ⟨567, true, (71157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [44, 26, 66, 19, 30, 29, 50], ⟨569, true, (39063/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [43, 22, 25, 66, 19, 61, 11], ⟨267, true, (10153/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 23, 26, 67, 68, 54, 16], ⟨467, true, (103941/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [40, 50, 62, 26, 14, 34, 32], ⟨357, true, (204553/500000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (204553/500000)⟩, ⟨467, true, (103941/1000000)⟩, ⟨267, true, (10153/62500)⟩, ⟨569, true, (39063/250000)⟩, ⟨567, true, (71157/500000)⟩, ⟨457, true, (34839/250000)⟩, ⟨345, false, (129069/500000)⟩, ⟨145, false, (296279/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [40, 26, 59, 12, 73, 17, 72], ⟨27, true, (125879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [14, 2, 25, 31, 36, 58, 26], ⟨156, true, (232359/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [41, 0, 12, 62, 17, 33], ⟨236, true, (153623/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [42, 1, 13, 63, 42], ⟨136, false, (17223/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [15, 8, 28, 64, 65, 59, 36], ⟨468, true, (127783/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 57, 29, 64, 13, 21], ⟨17, true, (29673/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [2, 58, 30, 65, 42, 24], ⟨147, true, (147543/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [3, 59, 31, 66, 42, 5], ⟨157, true, (20549/125000)⟩⟩]
def state46 : List Endpoint := [⟨157, true, (20549/125000)⟩, ⟨147, true, (147543/1000000)⟩, ⟨17, true, (29673/250000)⟩, ⟨468, true, (127783/1000000)⟩, ⟨136, false, (17223/31250)⟩, ⟨236, true, (153623/1000000)⟩, ⟨156, true, (232359/1000000)⟩, ⟨27, true, (125879/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [4, 60, 32, 67, 41, 61, 11], ⟨579, true, (72861/500000)⟩⟩, ⟨.polynomial 33, [10, 61], ⟨124, true, (703791/1000000)⟩⟩, ⟨.polynomial 34, [11, 62], ⟨134, true, (703791/1000000)⟩⟩, ⟨.polynomial 35, [15, 63], ⟨135, true, (185541/250000)⟩⟩, ⟨.polynomial 37, [32, 6, 5], ⟨14, true, (420509/1000000)⟩⟩, ⟨.polynomial 57, [82, 7, 5], ⟨15, true, (94021/250000)⟩⟩, ⟨.polynomial 38, [83, 82, 5], ⟨59, true, (165861/500000)⟩⟩, ⟨.polynomial 39, [9, 34, 67], ⟨16, true, (328197/1000000)⟩⟩]
def state47 : List Endpoint := [⟨16, true, (328197/1000000)⟩, ⟨59, true, (165861/500000)⟩, ⟨15, true, (94021/250000)⟩, ⟨14, true, (420509/1000000)⟩, ⟨135, true, (185541/250000)⟩, ⟨134, true, (703791/1000000)⟩, ⟨124, true, (703791/1000000)⟩, ⟨579, true, (72861/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [13, 80, 76], ⟨235, true, (339623/1000000)⟩⟩, ⟨.polynomial 42, [77, 75, 20], ⟨359, true, (85563/250000)⟩⟩, ⟨.polynomial 44, [19, 13, 68], ⟨478, true, (81181/250000)⟩⟩, ⟨.polynomial 7, [92, 7, 27, 2, 66], ⟨123, true, (56069/250000)⟩⟩, ⟨.polynomial 46, [3, 30, 0, 80, 59], ⟨236, true, (38447/250000)⟩⟩, ⟨.polynomial 9, [83, 31, 10, 81, 60], ⟨346, true, (121947/1000000)⟩⟩, ⟨.polynomial 58, [39, 79, 9, 88, 65], ⟨45, true, (190623/1000000)⟩⟩, ⟨.polynomial 63, [67, 30, 65, 29, 11], ⟨245, false, (296267/500000)⟩⟩]
def state48 : List Endpoint := [⟨245, false, (296267/500000)⟩, ⟨45, true, (190623/1000000)⟩, ⟨346, true, (121947/1000000)⟩, ⟨236, true, (38447/250000)⟩, ⟨123, true, (56069/250000)⟩, ⟨478, true, (81181/250000)⟩, ⟨359, true, (85563/250000)⟩, ⟨235, true, (339623/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨245, false, (296267/500000)⟩, ⟨45, true, (190623/1000000)⟩, ⟨346, true, (121947/1000000)⟩, ⟨236, true, (38447/250000)⟩, ⟨123, true, (56069/250000)⟩, ⟨478, true, (81181/250000)⟩, ⟨359, true, (85563/250000)⟩, ⟨16, true, (328197/1000000)⟩, ⟨59, true, (165861/500000)⟩, ⟨15, true, (94021/250000)⟩, ⟨135, true, (185541/250000)⟩, ⟨134, true, (703791/1000000)⟩, ⟨124, true, (703791/1000000)⟩, ⟨147, true, (147543/1000000)⟩, ⟨136, false, (17223/31250)⟩, ⟨156, true, (232359/1000000)⟩, ⟨27, true, (125879/1000000)⟩, ⟨357, true, (204553/500000)⟩, ⟨467, true, (103941/1000000)⟩, ⟨267, true, (10153/62500)⟩, ⟨567, true, (71157/500000)⟩, ⟨457, true, (34839/250000)⟩, ⟨13, true, (375581/1000000)⟩, ⟨234, true, (142531/1000000)⟩, ⟨136, true, (8387/25000)⟩, ⟨24, true, (402883/1000000)⟩, ⟨146, true, (170649/1000000)⟩, ⟨56, true, (191091/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 17, 20, 22, 23, 24, 25, 26, 28, 29, 32, 33, 34, 41, 42, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [22, 41, 7, 48, 14], ⟨17, true, (118757/1000000)⟩⟩, ⟨.polynomial 48, [5, 14, 13, 49, 30], ⟨127, true, (28107/250000)⟩⟩, ⟨.polynomial 49, [13, 43, 50, 28, 16], ⟨147, true, (29511/200000)⟩⟩, ⟨.polynomial 13, [13, 44, 51, 18, 17], ⟨157, true, (164443/1000000)⟩⟩, ⟨.polynomial 16, [28, 62, 45, 64, 52, 31, 39], ⟨367, true, (3741/25000)⟩⟩, ⟨.polynomial 65, [27, 59, 29, 30, 12, 28, 37], ⟨36, true, (3866/15625)⟩⟩, ⟨.polynomial 50, [31, 30, 60, 28, 65, 10, 35], ⟨26, true, (217851/1000000)⟩⟩, ⟨.polynomial 51, [8, 31, 52, 29, 66, 17, 36], ⟨56, true, (191559/1000000)⟩⟩]
def state49 : List Endpoint := [⟨56, true, (191559/1000000)⟩, ⟨26, true, (217851/1000000)⟩, ⟨36, true, (3866/15625)⟩, ⟨367, true, (3741/25000)⟩, ⟨157, true, (164443/1000000)⟩, ⟨147, true, (29511/200000)⟩, ⟨127, true, (28107/250000)⟩, ⟨17, true, (118757/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 52, [9, 56, 29, 30, 66, 19, 36], ⟨47, true, (30923/200000)⟩⟩, ⟨.polynomial 60, [1, 57, 29, 31, 67, 33, 37], ⟨67, true, (116903/1000000)⟩⟩, ⟨.polynomial 59, [20, 69, 19, 12, 32, 55, 46], ⟨146, true, (85461/500000)⟩⟩, ⟨.polynomial 26, [4, 70, 65], ⟨24, true, (403851/1000000)⟩⟩, ⟨.polynomial 27, [70, 11, 8], ⟨15, true, (1881/5000)⟩⟩, ⟨.polynomial 53, [12, 3, 54], ⟨16, true, (16433/50000)⟩⟩, ⟨.polynomial 28, [17, 67, 63], ⟨235, true, (84947/250000)⟩⟩, ⟨.polynomial 54, [13, 34, 56], ⟨126, true, (91969/250000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (91969/250000)⟩, ⟨235, true, (84947/250000)⟩, ⟨16, true, (16433/50000)⟩, ⟨15, true, (1881/5000)⟩, ⟨24, true, (403851/1000000)⟩, ⟨146, true, (85461/500000)⟩, ⟨67, true, (116903/1000000)⟩, ⟨47, true, (30923/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [45, 64, 13], ⟨347, false, (31797/50000)⟩⟩, ⟨.polynomial 29, [19, 12, 35], ⟨347, true, (46941/125000)⟩⟩, ⟨.polynomial 56, [46, 66, 14], ⟨357, false, (154763/250000)⟩⟩, ⟨.polynomial 31, [67, 14, 60], ⟨136, true, (8391/25000)⟩⟩, ⟨.polynomial 64, [5, 20], ⟨234, true, (71489/500000)⟩⟩, ⟨.polynomial 32, [8], ⟨13, true, (1881/5000)⟩⟩, ⟨.polynomial 61, [33], ⟨145, false, (296209/1000000)⟩⟩, ⟨.polynomial 62, [33], ⟨345, false, (64459/250000)⟩⟩]
def state51 : List Endpoint := [⟨345, false, (64459/250000)⟩, ⟨145, false, (296209/1000000)⟩, ⟨13, true, (1881/5000)⟩, ⟨234, true, (71489/500000)⟩, ⟨136, true, (8391/25000)⟩, ⟨357, false, (154763/250000)⟩, ⟨347, true, (46941/125000)⟩, ⟨347, false, (31797/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [62, 76, 81, 40, 25, 79, 67], ⟨457, true, (139463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 27, 84, 19, 83, 42, 0], ⟨567, true, (17811/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [63, 28, 85, 20, 34, 32, 69], ⟨569, true, (78141/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [62, 23, 26, 85, 20, 80, 11], ⟨267, true, (162841/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 24, 27, 86, 87, 73, 17], ⟨467, true, (5199/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [59, 69, 81, 27, 14, 39, 35], ⟨357, true, (204709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [59, 27, 78, 12, 92, 18, 91], ⟨27, true, (62991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [14, 2, 26, 33, 41, 77, 27], ⟨156, true, (23251/100000)⟩⟩]
def state52 : List Endpoint := [⟨156, true, (23251/100000)⟩, ⟨27, true, (62991/500000)⟩, ⟨357, true, (204709/500000)⟩, ⟨467, true, (5199/50000)⟩, ⟨267, true, (162841/1000000)⟩, ⟨569, true, (78141/500000)⟩, ⟨567, true, (17811/125000)⟩, ⟨457, true, (139463/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨156, true, (23251/100000)⟩, ⟨27, true, (62991/500000)⟩, ⟨357, true, (204709/500000)⟩, ⟨467, true, (5199/50000)⟩, ⟨267, true, (162841/1000000)⟩, ⟨569, true, (78141/500000)⟩, ⟨567, true, (17811/125000)⟩, ⟨457, true, (139463/1000000)⟩, ⟨345, false, (64459/250000)⟩, ⟨145, false, (296209/1000000)⟩, ⟨13, true, (1881/5000)⟩, ⟨234, true, (71489/500000)⟩, ⟨136, true, (8391/25000)⟩, ⟨357, false, (154763/250000)⟩, ⟨235, true, (84947/250000)⟩, ⟨16, true, (16433/50000)⟩, ⟨24, true, (403851/1000000)⟩, ⟨146, true, (85461/500000)⟩, ⟨67, true, (116903/1000000)⟩, ⟨47, true, (30923/200000)⟩, ⟨56, true, (191559/1000000)⟩, ⟨367, true, (3741/25000)⟩, ⟨123, true, (56069/250000)⟩, ⟨478, true, (81181/250000)⟩, ⟨359, true, (85563/250000)⟩, ⟨135, true, (185541/250000)⟩, ⟨134, true, (703791/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20, 21, 22, 23, 24, 27, 36, 37, 38, 42, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [27, 0, 12, 48, 14, 22], ⟨236, true, (153913/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [28, 1, 13, 49, 28], ⟨136, false, (110197/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [15, 8, 23, 50, 51, 45, 25], ⟨468, true, (127811/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 43, 24, 50, 13, 18], ⟨17, true, (29743/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [2, 44, 25, 51, 30, 21], ⟨147, true, (147641/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [3, 45, 26, 52, 30, 5], ⟨157, true, (164513/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [4, 46, 27, 53, 30, 47, 11], ⟨579, true, (18219/125000)⟩⟩, ⟨.polynomial 33, [10, 47], ⟨124, true, (70383/100000)⟩⟩]
def state53 : List Endpoint := [⟨124, true, (70383/100000)⟩, ⟨579, true, (18219/125000)⟩, ⟨157, true, (164513/1000000)⟩, ⟨147, true, (147641/1000000)⟩, ⟨17, true, (29743/250000)⟩, ⟨468, true, (127811/1000000)⟩, ⟨136, false, (110197/200000)⟩, ⟨236, true, (153913/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 34, [11, 48], ⟨134, true, (70383/100000)⟩⟩, ⟨.polynomial 35, [15, 49], ⟨135, true, (371169/500000)⟩⟩, ⟨.polynomial 37, [29, 6, 5], ⟨14, true, (105307/250000)⟩⟩, ⟨.polynomial 57, [68, 7, 5], ⟨15, true, (75297/200000)⟩⟩, ⟨.polynomial 38, [69, 68, 5], ⟨59, true, (41469/125000)⟩⟩, ⟨.polynomial 39, [9, 31, 53], ⟨16, true, (2631/8000)⟩⟩, ⟨.polynomial 40, [13, 66, 62], ⟨235, true, (339913/1000000)⟩⟩, ⟨.polynomial 42, [63, 61, 20], ⟨359, true, (171141/500000)⟩⟩]
def state54 : List Endpoint := [⟨359, true, (171141/500000)⟩, ⟨235, true, (339913/1000000)⟩, ⟨16, true, (2631/8000)⟩, ⟨59, true, (41469/125000)⟩, ⟨15, true, (75297/200000)⟩, ⟨14, true, (105307/250000)⟩, ⟨135, true, (371169/500000)⟩, ⟨134, true, (70383/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 44, [19, 13, 54], ⟨478, true, (324791/1000000)⟩⟩, ⟨.polynomial 7, [78, 7, 27, 2, 52], ⟨123, true, (224659/1000000)⟩⟩, ⟨.polynomial 66, [0, 67, 73, 9, 51], ⟨138, true, (65417/500000)⟩⟩, ⟨.polynomial 46, [4, 31, 1, 67, 46], ⟨236, true, (154001/1000000)⟩⟩, ⟨.polynomial 9, [70, 32, 11, 68, 47], ⟨346, true, (60987/500000)⟩⟩, ⟨.polynomial 58, [37, 66, 10, 75, 52], ⟨45, true, (47747/250000)⟩⟩, ⟨.polynomial 63, [54, 31, 52, 30, 12], ⟨245, false, (591983/1000000)⟩⟩, ⟨.polynomial 47, [33, 63, 9, 70, 21], ⟨17, true, (3719/31250)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (3719/31250)⟩, ⟨245, false, (591983/1000000)⟩, ⟨45, true, (47747/250000)⟩, ⟨346, true, (60987/500000)⟩, ⟨236, true, (154001/1000000)⟩, ⟨138, true, (65417/500000)⟩, ⟨123, true, (224659/1000000)⟩, ⟨478, true, (324791/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 48, [6, 19, 16, 71, 52], ⟨127, true, (56261/500000)⟩⟩, ⟨.polynomial 49, [16, 65, 72, 42, 23], ⟨147, true, (2307/15625)⟩⟩, ⟨.polynomial 13, [16, 66, 73, 26, 24], ⟨157, true, (164543/1000000)⟩⟩, ⟨.polynomial 16, [39, 84, 67, 86, 74, 47, 61], ⟨367, true, (4679/31250)⟩⟩, ⟨.polynomial 65, [38, 81, 40, 44, 14, 39, 59], ⟨36, true, (62053/250000)⟩⟩, ⟨.polynomial 50, [45, 41, 82, 39, 87, 11, 57], ⟨26, true, (109201/500000)⟩⟩, ⟨.polynomial 51, [8, 42, 74, 40, 88, 20, 58], ⟨56, true, (191817/1000000)⟩⟩, ⟨.polynomial 52, [9, 78, 38, 41, 88, 22, 58], ⟨47, true, (154803/1000000)⟩⟩]
def state56 : List Endpoint := [⟨47, true, (154803/1000000)⟩, ⟨56, true, (191817/1000000)⟩, ⟨26, true, (109201/500000)⟩, ⟨36, true, (62053/250000)⟩, ⟨367, true, (4679/31250)⟩, ⟨157, true, (164543/1000000)⟩, ⟨147, true, (2307/15625)⟩, ⟨127, true, (56261/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨47, true, (154803/1000000)⟩, ⟨56, true, (191817/1000000)⟩, ⟨26, true, (109201/500000)⟩, ⟨36, true, (62053/250000)⟩, ⟨367, true, (4679/31250)⟩, ⟨157, true, (164543/1000000)⟩, ⟨147, true, (2307/15625)⟩, ⟨127, true, (56261/500000)⟩, ⟨17, true, (3719/31250)⟩, ⟨245, false, (591983/1000000)⟩, ⟨45, true, (47747/250000)⟩, ⟨346, true, (60987/500000)⟩, ⟨236, true, (154001/1000000)⟩, ⟨138, true, (65417/500000)⟩, ⟨123, true, (224659/1000000)⟩, ⟨478, true, (324791/1000000)⟩, ⟨359, true, (171141/500000)⟩, ⟨235, true, (339913/1000000)⟩, ⟨59, true, (41469/125000)⟩, ⟨15, true, (75297/200000)⟩, ⟨135, true, (371169/500000)⟩, ⟨134, true, (70383/100000)⟩, ⟨579, true, (18219/125000)⟩, ⟨27, true, (62991/500000)⟩, ⟨357, true, (204709/500000)⟩, ⟨467, true, (5199/50000)⟩, ⟨267, true, (162841/1000000)⟩, ⟨567, true, (17811/125000)⟩, ⟨13, true, (1881/5000)⟩, ⟨136, true, (8391/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (297768468181/550000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 33, 34, 35, 36, 38, 42, 44, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [1, 47, 27, 28, 57, 29, 30], ⟨67, true, (58561/500000)⟩⟩, ⟨.polynomial 59, [21, 59, 20, 12, 29, 46, 37], ⟨146, true, (85537/500000)⟩⟩, ⟨.polynomial 67, [19, 42, 22, 53, 16, 24, 35], ⟨379, true, (158929/1000000)⟩⟩, ⟨.polynomial 26, [5, 61, 56], ⟨24, true, (202201/500000)⟩⟩, ⟨.polynomial 27, [61, 12, 9], ⟨15, true, (376551/1000000)⟩⟩, ⟨.polynomial 53, [13, 4, 46], ⟨16, true, (32913/100000)⟩⟩, ⟨.polynomial 28, [18, 58, 54], ⟨235, true, (340001/1000000)⟩⟩, ⟨.polynomial 54, [14, 33, 48], ⟨126, true, (368363/1000000)⟩⟩]
def state57 : List Endpoint := [⟨126, true, (368363/1000000)⟩, ⟨235, true, (340001/1000000)⟩, ⟨16, true, (32913/100000)⟩, ⟨15, true, (376551/1000000)⟩, ⟨24, true, (202201/500000)⟩, ⟨379, true, (158929/1000000)⟩, ⟨146, true, (85537/500000)⟩, ⟨67, true, (58561/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 55, [39, 55, 14], ⟨347, false, (635847/1000000)⟩⟩, ⟨.polynomial 29, [20, 13, 34], ⟨347, true, (187841/500000)⟩⟩, ⟨.polynomial 56, [40, 57, 15], ⟨357, false, (77369/125000)⟩⟩, ⟨.polynomial 31, [58, 15, 52], ⟨136, true, (20983/62500)⟩⟩, ⟨.polynomial 68, [59, 9, 52], ⟨139, true, (344929/1000000)⟩⟩, ⟨.polynomial 64, [6, 22], ⟨234, true, (143251/1000000)⟩⟩, ⟨.polynomial 32, [9], ⟨13, true, (376551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [53, 66, 71, 38, 25, 69, 58], ⟨457, true, (69761/500000)⟩⟩]
def state58 : List Endpoint := [⟨457, true, (69761/500000)⟩, ⟨13, true, (376551/1000000)⟩, ⟨234, true, (143251/1000000)⟩, ⟨139, true, (344929/1000000)⟩, ⟨136, true, (20983/62500)⟩, ⟨357, false, (77369/125000)⟩, ⟨347, true, (187841/500000)⟩, ⟨347, false, (635847/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 27, 74, 19, 73, 40, 0], ⟨567, true, (28517/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [54, 28, 75, 20, 35, 33, 60], ⟨569, true, (156297/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 23, 26, 75, 20, 70, 10], ⟨267, true, (32613/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 24, 27, 76, 77, 64, 17], ⟨467, true, (104001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 18, 12, 73, 75, 69, 33], ⟨368, true, (48507/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [53, 61, 72, 28, 14, 41, 37], ⟨357, true, (409587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [53, 28, 69, 12, 83, 18, 82], ⟨27, true, (126041/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [14, 3, 27, 34, 43, 69, 28], ⟨156, true, (58149/250000)⟩⟩]
def state59 : List Endpoint := [⟨156, true, (58149/250000)⟩, ⟨27, true, (126041/1000000)⟩, ⟨357, true, (409587/1000000)⟩, ⟨368, true, (48507/500000)⟩, ⟨467, true, (104001/1000000)⟩, ⟨267, true, (32613/200000)⟩, ⟨569, true, (156297/1000000)⟩, ⟨567, true, (28517/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [54, 0, 12, 72, 17, 38], ⟨236, true, (154069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [55, 1, 13, 73, 75, 46], ⟨346, true, (60993/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [56, 2, 14, 74, 56], ⟨136, false, (550899/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [57, 32, 74, 5, 86, 12], ⟨37, true, (3637/15625)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [17, 11, 32, 76, 77, 72, 43], ⟨468, true, (127827/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [2, 70, 33, 76, 14, 23], ⟨17, true, (119129/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [3, 71, 34, 77, 51, 28], ⟨147, true, (9231/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [4, 72, 35, 78, 51, 7], ⟨157, true, (164583/1000000)⟩⟩]
def state60 : List Endpoint := [⟨157, true, (164583/1000000)⟩, ⟨147, true, (9231/62500)⟩, ⟨17, true, (119129/1000000)⟩, ⟨468, true, (127827/1000000)⟩, ⟨37, true, (3637/15625)⟩, ⟨136, false, (550899/1000000)⟩, ⟨346, true, (60993/500000)⟩, ⟨236, true, (154069/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨157, true, (164583/1000000)⟩, ⟨147, true, (9231/62500)⟩, ⟨17, true, (119129/1000000)⟩, ⟨468, true, (127827/1000000)⟩, ⟨37, true, (3637/15625)⟩, ⟨136, false, (550899/1000000)⟩, ⟨346, true, (60993/500000)⟩, ⟨236, true, (154069/1000000)⟩, ⟨156, true, (58149/250000)⟩, ⟨27, true, (126041/1000000)⟩, ⟨357, true, (409587/1000000)⟩, ⟨368, true, (48507/500000)⟩, ⟨467, true, (104001/1000000)⟩, ⟨267, true, (32613/200000)⟩, ⟨569, true, (156297/1000000)⟩, ⟨567, true, (28517/200000)⟩, ⟨457, true, (69761/500000)⟩, ⟨13, true, (376551/1000000)⟩, ⟨234, true, (143251/1000000)⟩, ⟨139, true, (344929/1000000)⟩, ⟨136, true, (20983/62500)⟩, ⟨24, true, (202201/500000)⟩, ⟨146, true, (85537/500000)⟩, ⟨67, true, (58561/500000)⟩, ⟨47, true, (154803/1000000)⟩, ⟨56, true, (191817/1000000)⟩, ⟨36, true, (62053/250000)⟩, ⟨367, true, (4679/31250)⟩, ⟨359, true, (171141/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 28, 30, 31, 32, 33, 35, 36, 48, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [5, 38, 27, 44, 28, 39, 14], ⟨579, true, (18221/125000)⟩⟩, ⟨.polynomial 33, [13, 39], ⟨124, true, (703851/1000000)⟩⟩, ⟨.polynomial 34, [14, 40], ⟨134, true, (703851/1000000)⟩⟩, ⟨.polynomial 35, [18, 41], ⟨135, true, (148487/200000)⟩⟩, ⟨.polynomial 69, [13, 57, 52], ⟨29, true, (312041/1000000)⟩⟩, ⟨.polynomial 70, [31, 60, 11], ⟨34, true, (231599/500000)⟩⟩, ⟨.polynomial 37, [30, 8, 7], ⟨14, true, (105407/250000)⟩⟩, ⟨.polynomial 57, [61, 9, 7], ⟨15, true, (47089/125000)⟩⟩]
def state61 : List Endpoint := [⟨15, true, (47089/125000)⟩, ⟨14, true, (105407/250000)⟩, ⟨34, true, (231599/500000)⟩, ⟨29, true, (312041/1000000)⟩, ⟨135, true, (148487/200000)⟩, ⟨134, true, (703851/1000000)⟩, ⟨124, true, (703851/1000000)⟩, ⟨579, true, (18221/125000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 38, [62, 61, 7], ⟨59, true, (41471/125000)⟩⟩, ⟨.polynomial 39, [11, 32, 47], ⟨16, true, (329251/1000000)⟩⟩, ⟨.polynomial 40, [17, 59, 55], ⟨235, true, (340069/1000000)⟩⟩, ⟨.polynomial 71, [41, 55, 12], ⟨347, false, (635799/1000000)⟩⟩, ⟨.polynomial 44, [24, 15, 48], ⟨478, true, (81207/250000)⟩⟩, ⟨.polynomial 7, [70, 9, 30, 2, 46], ⟨123, true, (28109/125000)⟩⟩, ⟨.polynomial 46, [3, 34, 0, 59, 43], ⟨236, true, (77059/500000)⟩⟩, ⟨.polynomial 9, [62, 35, 12, 60, 44], ⟨346, true, (30497/250000)⟩⟩]
def state62 : List Endpoint := [⟨346, true, (30497/250000)⟩, ⟨236, true, (77059/500000)⟩, ⟨123, true, (28109/125000)⟩, ⟨478, true, (81207/250000)⟩, ⟨347, false, (635799/1000000)⟩, ⟨235, true, (340069/1000000)⟩, ⟨16, true, (329251/1000000)⟩, ⟨59, true, (41471/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 58, [37, 59, 9, 67, 47], ⟨45, true, (191193/1000000)⟩⟩, ⟨.polynomial 47, [34, 55, 7, 61, 22], ⟨17, true, (119149/1000000)⟩⟩, ⟨.polynomial 48, [4, 19, 16, 62, 48], ⟨127, true, (56287/500000)⟩⟩, ⟨.polynomial 72, [16, 58, 38, 62, 48], ⟨149, true, (24657/200000)⟩⟩, ⟨.polynomial 49, [17, 58, 64, 42, 25], ⟨147, true, (1477/10000)⟩⟩, ⟨.polynomial 13, [17, 59, 65, 29, 26], ⟨157, true, (164599/1000000)⟩⟩, ⟨.polynomial 16, [42, 76, 60, 78, 66, 47, 54], ⟨367, true, (149777/1000000)⟩⟩, ⟨.polynomial 65, [40, 73, 43, 44, 13, 41, 54], ⟨36, true, (49733/200000)⟩⟩]
def state63 : List Endpoint := [⟨36, true, (49733/200000)⟩, ⟨367, true, (149777/1000000)⟩, ⟨157, true, (164599/1000000)⟩, ⟨147, true, (1477/10000)⟩, ⟨149, true, (24657/200000)⟩, ⟨127, true, (56287/500000)⟩, ⟨17, true, (119149/1000000)⟩, ⟨45, true, (191193/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 51, [7, 44, 66, 41, 79, 20, 54], ⟨56, true, (191963/1000000)⟩⟩, ⟨.polynomial 52, [8, 69, 41, 42, 79, 22, 54], ⟨47, true, (38727/250000)⟩⟩, ⟨.polynomial 60, [1, 70, 41, 43, 80, 46, 55], ⟨67, true, (58623/500000)⟩⟩, ⟨.polynomial 59, [23, 82, 19, 11, 44, 69, 60], ⟨146, true, (171159/1000000)⟩⟩, ⟨.polynomial 73, [22, 64, 2, 39, 32, 31, 16], ⟨68, true, (138187/1000000)⟩⟩, ⟨.polynomial 74, [84, 0, 32], ⟨48, true, (179507/500000)⟩⟩, ⟨.polynomial 27, [84, 12, 8], ⟨15, true, (94187/250000)⟩⟩, ⟨.polynomial 53, [13, 4, 69], ⟨16, true, (65879/200000)⟩⟩]
def state64 : List Endpoint := [⟨16, true, (65879/200000)⟩, ⟨15, true, (94187/250000)⟩, ⟨48, true, (179507/500000)⟩, ⟨68, true, (138187/1000000)⟩, ⟨146, true, (171159/1000000)⟩, ⟨67, true, (58623/500000)⟩, ⟨47, true, (38727/250000)⟩, ⟨56, true, (191963/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨16, true, (65879/200000)⟩, ⟨15, true, (94187/250000)⟩, ⟨48, true, (179507/500000)⟩, ⟨68, true, (138187/1000000)⟩, ⟨146, true, (171159/1000000)⟩, ⟨36, true, (49733/200000)⟩, ⟨367, true, (149777/1000000)⟩, ⟨157, true, (164599/1000000)⟩, ⟨147, true, (1477/10000)⟩, ⟨149, true, (24657/200000)⟩, ⟨127, true, (56287/500000)⟩, ⟨17, true, (119149/1000000)⟩, ⟨45, true, (191193/1000000)⟩, ⟨346, true, (30497/250000)⟩, ⟨236, true, (77059/500000)⟩, ⟨123, true, (28109/125000)⟩, ⟨478, true, (81207/250000)⟩, ⟨59, true, (41471/125000)⟩, ⟨29, true, (312041/1000000)⟩, ⟨135, true, (148487/200000)⟩, ⟨134, true, (703851/1000000)⟩, ⟨27, true, (126041/1000000)⟩, ⟨357, true, (409587/1000000)⟩, ⟨267, true, (32613/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (14249163/25100000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 27, 28, 29, 41, 42, 45, 61, 62, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 89] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 28, [14, 40, 37], ⟨235, true, (170059/500000)⟩⟩, ⟨.polynomial 54, [11, 24, 31], ⟨126, true, (368639/1000000)⟩⟩, ⟨.polynomial 75, [12, 41, 31], ⟨129, true, (149287/500000)⟩⟩, ⟨.polynomial 55, [28, 39, 11], ⟨347, false, (127159/200000)⟩⟩, ⟨.polynomial 56, [28, 40, 11], ⟨357, false, (38681/62500)⟩⟩, ⟨.polynomial 31, [41, 11, 35], ⟨136, true, (335777/1000000)⟩⟩, ⟨.polynomial 32, [7], ⟨13, true, (94187/250000)⟩⟩, ⟨.polynomial 61, [27], ⟨145, false, (296149/1000000)⟩⟩]
def state65 : List Endpoint := [⟨145, false, (296149/1000000)⟩, ⟨13, true, (94187/250000)⟩, ⟨136, true, (335777/1000000)⟩, ⟨357, false, (38681/62500)⟩, ⟨347, false, (127159/200000)⟩, ⟨129, true, (149287/500000)⟩, ⟨126, true, (368639/1000000)⟩, ⟨235, true, (170059/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 62, [27], ⟨345, false, (51513/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [37, 48, 52, 30, 21, 50, 41], ⟨457, true, (34889/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [37, 23, 55, 15, 54, 32, 0], ⟨567, true, (1783/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 18, 22, 55, 56, 45, 15], ⟨467, true, (104013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [8, 0, 18, 25, 31, 47, 19], ⟨156, true, (58161/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [37, 0, 7, 50, 12, 28], ⟨236, true, (38539/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [38, 1, 8, 51, 38], ⟨136, false, (550851/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [10, 4, 21, 52, 53, 48, 31], ⟨468, true, (31959/250000)⟩⟩]
def state66 : List Endpoint := [⟨468, true, (31959/250000)⟩, ⟨136, false, (550851/1000000)⟩, ⟨236, true, (38539/250000)⟩, ⟨156, true, (58161/250000)⟩, ⟨467, true, (104013/1000000)⟩, ⟨567, true, (1783/12500)⟩, ⟨457, true, (34889/250000)⟩, ⟨345, false, (51513/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 46, 22, 52, 9, 16], ⟨17, true, (119217/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [2, 47, 23, 53, 37, 21], ⟨147, true, (147727/1000000)⟩⟩]
def state67 : List Endpoint := [⟨147, true, (147727/1000000)⟩, ⟨17, true, (119217/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-312041/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-94187/250000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-179507/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-41471/125000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-170059/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((-148487/200000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor8 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-703851/1000000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-148487/200000),[])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-703851/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-38539/250000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-31959/250000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-65879/200000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-81207/250000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-119217/1000000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-104013/1000000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-171159/1000000),[])]
def factor20 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-147727/1000000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-138187/1000000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-368639/1000000),[])]
def factor26 : Polynomial := [(1,[5]),(-1,[3])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]),(-1,[3])]
def factor34 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-149287/500000),[])]
def factor35 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-24657/200000),[])]
def factor36 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-335777/1000000),[])]
def factor37 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (312041/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((312041/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (94187/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((94187/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (179507/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((179507/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (41471/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((41471/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨235, true, (170059/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((170059/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨345, false, (51513/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((51513/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (703851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((703851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (148487/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((148487/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (296149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((296149/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (38539/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((38539/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (31959/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((31959/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (65879/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((65879/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (81207/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((81207/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (119217/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((119217/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (104013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((104013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (171159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((171159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (147727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((147727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (138187/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((138187/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (368639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((368639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨129, true, (149287/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((149287/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (24657/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((24657/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (335777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((335777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((130671/1000000),(17689/40000)), ((32599/200000),(133669/250000)), ((329487/500000),(874509/1000000)), ((38523/62500),(871709/1000000)), ((329487/500000),(874509/1000000)), ((38523/62500),(871709/1000000)), ((457523/1000000),(390883/500000)), ((342741/1000000),(343203/500000)), ((80411/500000),(85049/200000)), ((396629/1000000),(715661/1000000)), ((813559/1000000),1), ((130671/1000000),(121613/250000)), ((29919/200000),(493249/1000000)), ((98199/125000),1)]

def box0 : Box := [((31/251),(446659/1000000)), ((33681/250000),(536377/1000000)), ((267687/500000),(175237/200000)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((553341/1000000),(220/251)), ((370523/1000000),(220/251)), ((8993/50000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((141323/200000),1), ((1003/8000),(517481/1000000)), ((31/251),(497977/1000000)), ((141323/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(33681/250000)⟩, ⟨1,0,false,(446659/1000000)⟩, ⟨1,5,true,(553341/1000000)⟩, ⟨2,11,false,(517481/1000000)⟩, ⟨3,12,false,(497977/1000000)⟩, ⟨4,11,true,(1003/8000)⟩, ⟨5,1,false,(536377/1000000)⟩, ⟨6,2,false,(175237/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(446659/1000000)), ((33681/250000),(536377/1000000)), ((267687/500000),(175237/200000)), ((151097/250000),(220/251)), ((634471/1000000),(220/251)), ((553341/1000000),(220/251)), ((370523/1000000),(414903/500000)), ((51977/250000),(733331/1000000)), ((31/251),(513769/1000000)), ((88279/250000),(743379/1000000)), ((707939/1000000),1), ((1003/8000),(517481/1000000)), ((31/251),(497977/1000000)), ((722383/1000000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(707939/1000000)⟩, ⟨7,4,true,(626359/1000000)⟩, ⟨8,3,true,(277011/500000)⟩, ⟨9,4,true,(634471/1000000)⟩, ⟨10,3,true,(151097/250000)⟩, ⟨11,13,true,(722383/1000000)⟩, ⟨12,7,true,(51977/250000)⟩, ⟨13,6,false,(414903/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(446659/1000000)), ((33681/250000),(536377/1000000)), ((267687/500000),(175237/200000)), ((151097/250000),(220/251)), ((634471/1000000),(220/251)), ((553341/1000000),(220/251)), ((8749/20000),(414903/500000)), ((26251/100000),(88167/125000)), ((6333/40000),(513769/1000000)), ((88279/250000),(11387/15625)), ((707939/1000000),1), ((1003/8000),(101179/200000)), ((31/251),(497977/1000000)), ((722383/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(8749/20000)⟩, ⟨15,11,false,(101179/200000)⟩, ⟨16,8,true,(6333/40000)⟩, ⟨17,7,false,(725999/1000000)⟩, ⟨18,9,false,(367853/500000)⟩, ⟨19,7,false,(88167/125000)⟩, ⟨20,9,false,(11387/15625)⟩, ⟨21,7,true,(26251/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(446659/1000000)), ((33681/250000),(536377/1000000)), ((634471/1000000),(175237/200000)), ((151097/250000),(220/251)), ((634471/1000000),(175237/200000)), ((151097/250000),(220/251)), ((446891/1000000),(783403/1000000)), ((26251/100000),(88167/125000)), ((6333/40000),(428481/1000000)), ((77587/200000),(11387/15625)), ((707939/1000000),1), ((1003/8000),(101179/200000)), ((31/251),(497977/1000000)), ((722383/1000000),1)]
def cutGroup3 : List Cut := [⟨22,8,false,(249579/500000)⟩, ⟨22,9,true,(77587/200000)⟩, ⟨23,8,false,(428481/1000000)⟩, ⟨24,6,false,(783403/1000000)⟩, ⟨25,6,true,(446891/1000000)⟩, ⟨26,5,true,(151097/250000)⟩, ⟨27,2,true,(634471/1000000)⟩, ⟨27,4,false,(175237/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31357/250000),(55807/125000)), ((5061/31250),(536377/1000000)), ((634471/1000000),(175237/200000)), ((151097/250000),(175237/200000)), ((634471/1000000),(175237/200000)), ((151097/250000),(438221/500000)), ((446891/1000000),(783403/1000000)), ((26251/100000),(88167/125000)), ((6333/40000),(428481/1000000)), ((77587/200000),(11387/15625)), ((707939/1000000),1), ((31357/250000),(101179/200000)), ((15479/125000),(497977/1000000)), ((722383/1000000),1)]
def cutGroup4 : List Cut := [⟨28,0,true,(31357/250000)⟩, ⟨29,11,true,(31357/250000)⟩, ⟨30,3,false,(438221/500000)⟩, ⟨31,5,false,(438221/500000)⟩, ⟨32,12,true,(15479/125000)⟩, ⟨33,3,false,(175237/200000)⟩, ⟨0,1,true,(5061/31250)⟩, ⟨1,0,false,(55807/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31357/250000),(55807/125000)), ((5061/31250),(536067/1000000)), ((634471/1000000),(218833/250000)), ((302209/500000),(175237/200000)), ((131089/200000),(175237/200000)), ((151097/250000),(438221/500000)), ((446891/1000000),(783403/1000000)), ((26251/100000),(88167/125000)), ((6333/40000),(428481/1000000)), ((77587/200000),(11387/15625)), ((794933/1000000),1), ((130209/1000000),(101179/200000)), ((143119/1000000),(496837/1000000)), ((722383/1000000),1)]
def cutGroup5 : List Cut := [⟨3,12,false,(496837/1000000)⟩, ⟨4,11,true,(130209/1000000)⟩, ⟨5,1,false,(536067/1000000)⟩, ⟨34,12,true,(143119/1000000)⟩, ⟨6,2,false,(218833/250000)⟩, ⟨6,10,true,(794933/1000000)⟩, ⟨7,4,true,(131089/200000)⟩, ⟨8,3,true,(302209/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31357/250000),(55807/125000)), ((5061/31250),(536067/1000000)), ((634471/1000000),(218833/250000)), ((613123/1000000),(175237/200000)), ((131089/200000),(175237/200000)), ((151097/250000),(54571/62500)), ((446891/1000000),(783403/1000000)), ((81067/250000),(88167/125000)), ((159443/1000000),(428481/1000000)), ((77587/200000),(45017/62500)), ((794933/1000000),1), ((130209/1000000),(98051/200000)), ((143119/1000000),(496837/1000000)), ((15503/20000),1)]
def cutGroup6 : List Cut := [⟨10,3,true,(613123/1000000)⟩, ⟨35,13,true,(728923/1000000)⟩, ⟨11,5,false,(54571/62500)⟩, ⟨11,13,true,(15503/20000)⟩, ⟨36,7,true,(81067/250000)⟩, ⟨15,11,false,(98051/200000)⟩, ⟨16,8,true,(159443/1000000)⟩, ⟨18,9,false,(45017/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31357/250000),(55807/125000)), ((5061/31250),(536067/1000000)), ((634471/1000000),(218833/250000)), ((613123/1000000),(54571/62500)), ((131089/200000),(175237/200000)), ((613123/1000000),(54571/62500)), ((456149/1000000),(782921/1000000)), ((81067/250000),(690107/1000000)), ((159443/1000000),(21387/50000)), ((390719/1000000),(45017/62500)), ((794933/1000000),1), ((130209/1000000),(98051/200000)), ((143119/1000000),(496837/1000000)), ((15503/20000),1)]
def cutGroup7 : List Cut := [⟨19,7,false,(352183/500000)⟩, ⟨22,9,true,(390719/1000000)⟩, ⟨37,7,false,(690107/1000000)⟩, ⟨23,8,false,(21387/50000)⟩, ⟨24,6,false,(782921/1000000)⟩, ⟨25,6,true,(456149/1000000)⟩, ⟨26,3,false,(54571/62500)⟩, ⟨26,5,true,(613123/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((26073/200000),(55807/125000)), ((5061/31250),(536067/1000000)), ((131089/200000),(437397/500000)), ((613123/1000000),(174579/200000)), ((131089/200000),(437397/500000)), ((613123/1000000),(174579/200000)), ((456149/1000000),(782921/1000000)), ((81067/250000),(690107/1000000)), ((159443/1000000),(21387/50000)), ((390719/1000000),(45017/62500)), ((794933/1000000),1), ((26073/200000),(98051/200000)), ((143119/1000000),(496837/1000000)), ((15503/20000),1)]
def cutGroup8 : List Cut := [⟨27,2,true,(131089/200000)⟩, ⟨27,4,false,(218833/250000)⟩, ⟨28,0,true,(26073/200000)⟩, ⟨29,11,true,(26073/200000)⟩, ⟨38,2,false,(437397/500000)⟩, ⟨39,4,false,(437397/500000)⟩, ⟨30,3,false,(174579/200000)⟩, ⟨31,5,false,(174579/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((130463/1000000),(17689/40000)), ((32599/200000),(133669/250000)), ((131089/200000),(54669/62500)), ((613123/1000000),(174579/200000)), ((131089/200000),(437397/500000)), ((613123/1000000),(174579/200000)), ((456149/1000000),(782921/1000000)), ((81067/250000),(690107/1000000)), ((159443/1000000),(21387/50000)), ((390719/1000000),(45017/62500)), ((794933/1000000),1), ((65327/500000),(98051/200000)), ((29919/200000),(493249/1000000)), ((15503/20000),1)]
def cutGroup9 : List Cut := [⟨40,0,true,(130463/1000000)⟩, ⟨0,1,true,(32599/200000)⟩, ⟨1,0,false,(17689/40000)⟩, ⟨3,12,false,(493249/1000000)⟩, ⟨4,11,true,(65327/500000)⟩, ⟨5,1,false,(133669/250000)⟩, ⟨34,12,true,(29919/200000)⟩, ⟨6,2,false,(54669/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((130463/1000000),(17689/40000)), ((32599/200000),(133669/250000)), ((131089/200000),(54669/62500)), ((38523/62500),(174579/200000)), ((329487/500000),(437397/500000)), ((613123/1000000),(10897/12500)), ((456149/1000000),(782921/1000000)), ((342741/1000000),(690107/1000000)), ((159443/1000000),(21387/50000)), ((390719/1000000),(45017/62500)), ((813559/1000000),1), ((65327/500000),(121613/250000)), ((29919/200000),(493249/1000000)), ((98199/125000),1)]
def cutGroup10 : List Cut := [⟨6,10,true,(813559/1000000)⟩, ⟨7,4,true,(329487/500000)⟩, ⟨8,3,true,(614987/1000000)⟩, ⟨10,3,true,(38523/62500)⟩, ⟨11,5,false,(10897/12500)⟩, ⟨11,13,true,(98199/125000)⟩, ⟨36,7,true,(342741/1000000)⟩, ⟨15,11,false,(121613/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((130463/1000000),(17689/40000)), ((32599/200000),(133669/250000)), ((131089/200000),(54669/62500)), ((38523/62500),(10897/12500)), ((329487/500000),(437397/500000)), ((613123/1000000),(10897/12500)), ((457523/1000000),(390883/500000)), ((342741/1000000),(343203/500000)), ((80411/500000),(85049/200000)), ((396629/1000000),(715661/1000000)), ((813559/1000000),1), ((65327/500000),(121613/250000)), ((29919/200000),(493249/1000000)), ((98199/125000),1)]
def cutGroup11 : List Cut := [⟨16,8,true,(80411/500000)⟩, ⟨18,9,false,(715661/1000000)⟩, ⟨22,9,true,(396629/1000000)⟩, ⟨37,7,false,(343203/500000)⟩, ⟨23,8,false,(85049/200000)⟩, ⟨24,6,false,(390883/500000)⟩, ⟨25,6,true,(457523/1000000)⟩, ⟨26,3,false,(10897/12500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((130671/1000000),(17689/40000)), ((32599/200000),(133669/250000)), ((329487/500000),(874509/1000000)), ((38523/62500),(871709/1000000)), ((329487/500000),(874509/1000000)), ((38523/62500),(10897/12500)), ((457523/1000000),(390883/500000)), ((342741/1000000),(343203/500000)), ((80411/500000),(85049/200000)), ((396629/1000000),(715661/1000000)), ((813559/1000000),1), ((130671/1000000),(121613/250000)), ((29919/200000),(493249/1000000)), ((98199/125000),1)]
def cutGroup12 : List Cut := [⟨26,5,true,(38523/62500)⟩, ⟨27,2,true,(329487/500000)⟩, ⟨27,4,false,(54669/62500)⟩, ⟨28,0,true,(130671/1000000)⟩, ⟨29,11,true,(130671/1000000)⟩, ⟨38,2,false,(874509/1000000)⟩, ⟨39,4,false,(874509/1000000)⟩, ⟨30,3,false,(871709/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨31,5,false,(871709/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmpmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact coordinate_bounds p hbox hs hstate67


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-115328455319/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-15622698293/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6381421917/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-20674954179/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((65530345209/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-116000422439/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((9753429321/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((62954268593/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-15614067951/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-233729/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((11315117487/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-3404994111/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((29134859039/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-163985604807/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((499619169/781250000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (808378397773/1000000000000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨136, false, (139840649743/250000000000)⟩, ⟨358, false, (170513/500000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨349, false, (785056258711/1000000000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨125, false, (830911484597/1000000000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨245, false, (33206213483/62500000000)⟩, ⟨235, false, (355757/500000)⟩, ⟨59, false, (315094381353/500000000000)⟩, ⟨58, false, (869329/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨14, false, (370519/500000)⟩, ⟨39, false, (41234468727/50000000000)⟩, ⟨36, false, (588149404101/1000000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨25, false, (27398345937/40000000000)⟩, ⟨24, false, (41991236699/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (29293786517/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (45546844161/250000000000)⟩, ⟨35, true, (329487/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (94351337583/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (808378397773/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((808378397773/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (499619169/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((499619169/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (139840649743/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((139840649743/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (170513/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((170513/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (785056258711/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((785056258711/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (871709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((871709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31821357679/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31821357679/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (830911484597/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((830911484597/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (871709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((871709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (33206213483/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((33206213483/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (355757/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((355757/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (315094381353/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((315094381353/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (869329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((869329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (324022200171/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((324022200171/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (370519/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((370519/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (41234468727/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((41234468727/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (588149404101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((588149404101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (204453155839/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((204453155839/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (529262692483/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((529262692483/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (27398345937/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((27398345937/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (41991236699/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((41991236699/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (128291/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-128291/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (125491/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125491/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (29293786517/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-29293786517/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (45546844161/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-45546844161/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (329487/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-329487/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (94351337583/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-94351337583/1000000000000))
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
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 2 3 4 1 6
def clause : Clause := [[(1,[134, 26]), (-1,[146, 23]), (-1,[136, 24]), (-1,[346, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [[(-1,[46, 359]), (1,[469, 35]), (-1,[69, 345]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 9 0 3 4 6
def clause : Clause := [[(1,[34, 569]), (-1,[346, 59]), (-1,[46, 359]), (-1,[36, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (-1,[56, 137]), (1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (1,[357, 68]), (-1,[57, 368]), (-1,[37, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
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
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    signed_clause hs C66.terms (by
      have h := p.upper_area.1
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have h := p.upper_area.2
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [69, 63, 50], ⟨24, true, (280351/1000000)⟩⟩, ⟨.polynomial 1, [5, 42, 40], ⟨156, false, (502509/1000000)⟩⟩, ⟨.polynomial 2, [6, 40, 31], ⟨357, false, (688509/1000000)⟩⟩, ⟨.polynomial 3, [74, 65, 73, 69, 24], ⟨13, true, (127353/1000000)⟩⟩, ⟨.polynomial 4, [75, 64, 71, 70, 20], ⟨25, true, (254399/1000000)⟩⟩, ⟨.polynomial 4, [76, 65, 72, 71, 26], ⟨39, true, (38287/125000)⟩⟩, ⟨.polynomial 5, [72, 61, 0, 67, 18], ⟨37, true, (142449/1000000)⟩⟩, ⟨.polynomial 6, [73, 46, 3, 48, 11], ⟨36, true, (223779/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (223779/1000000)⟩, ⟨37, true, (142449/1000000)⟩, ⟨39, true, (38287/125000)⟩, ⟨25, true, (254399/1000000)⟩, ⟨13, true, (127353/1000000)⟩, ⟨357, false, (688509/1000000)⟩, ⟨156, false, (502509/1000000)⟩, ⟨24, true, (280351/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [53, 47, 52, 49, 12], ⟨346, true, (113839/1000000)⟩⟩, ⟨.polynomial 8, [73, 59, 72, 60, 31], ⟨146, true, (33671/250000)⟩⟩, ⟨.polynomial 9, [5, 51, 76, 58, 21], ⟨56, true, (14923/125000)⟩⟩, ⟨.polynomial 10, [55, 36, 49, 1, 13], ⟨147, true, (137777/1000000)⟩⟩, ⟨.polynomial 11, [60, 51, 59, 53, 10], ⟨236, true, (103269/1000000)⟩⟩, ⟨.polynomial 12, [3, 84, 52, 12, 4, 83, 19], ⟨26, true, (116243/1000000)⟩⟩, ⟨.polynomial 13, [53, 75, 39, 80, 52, 3, 28], ⟨367, true, (7587/50000)⟩⟩, ⟨.polynomial 14, [67, 74, 50, 1, 64, 78, 24], ⟨56, true, (19551/125000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (19551/125000)⟩, ⟨367, true, (7587/50000)⟩, ⟨26, true, (116243/1000000)⟩, ⟨236, true, (103269/1000000)⟩, ⟨147, true, (137777/1000000)⟩, ⟨56, true, (14923/125000)⟩, ⟨146, true, (33671/250000)⟩, ⟨346, true, (113839/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [68, 74, 51, 84, 67, 77, 24], ⟨47, true, (61631/500000)⟩⟩, ⟨.polynomial 16, [69, 74, 52, 84, 68, 77, 25], ⟨49, true, (76833/250000)⟩⟩, ⟨.polynomial 17, [81, 58, 74, 63, 0, 59, 36], ⟨469, true, (102389/1000000)⟩⟩, ⟨.polynomial 18, [10, 79, 82, 59, 11, 51, 38], ⟨569, true, (96011/1000000)⟩⟩, ⟨.polynomial 19, [86, 45, 61, 78, 4, 58, 37], ⟨157, true, (35909/250000)⟩⟩, ⟨.polynomial 20, [66, 46, 56, 6, 63, 52, 27], ⟨567, true, (343/3125)⟩⟩, ⟨.polynomial 21, [88, 45, 83, 59, 15, 49, 19], ⟨68, true, (120813/1000000)⟩⟩, ⟨.polynomial 22, [94, 49, 77, 78, 89, 69, 44], ⟨379, true, (6999/50000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (6999/50000)⟩, ⟨68, true, (120813/1000000)⟩, ⟨567, true, (343/3125)⟩, ⟨157, true, (35909/250000)⟩, ⟨569, true, (96011/1000000)⟩, ⟨469, true, (102389/1000000)⟩, ⟨49, true, (76833/250000)⟩, ⟨47, true, (61631/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [10, 87, 74], ⟨24, true, (302243/1000000)⟩⟩, ⟨.polynomial 24, [18, 80, 1], ⟨39, true, (375429/1000000)⟩⟩, ⟨.polynomial 25, [9, 84, 14], ⟨14, true, (354039/1000000)⟩⟩, ⟨.polynomial 26, [88, 85, 6], ⟨15, true, (82409/250000)⟩⟩, ⟨.polynomial 27, [15, 76, 69], ⟨235, true, (289269/1000000)⟩⟩, ⟨.polynomial 28, [20, 14, 60], ⟨347, true, (358579/1000000)⟩⟩, ⟨.polynomial 29, [71, 15, 8], ⟨357, true, (709/2000)⟩⟩, ⟨.polynomial 30, [72, 67, 11], ⟨359, true, (282011/1000000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (282011/1000000)⟩, ⟨357, true, (709/2000)⟩, ⟨347, true, (358579/1000000)⟩, ⟨235, true, (289269/1000000)⟩, ⟨15, true, (82409/250000)⟩, ⟨14, true, (354039/1000000)⟩, ⟨39, true, (375429/1000000)⟩, ⟨24, true, (302243/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [70, 17, 57], ⟨136, true, (16887/50000)⟩⟩, ⟨.polynomial 32, [4, 43], ⟨234, true, (27807/200000)⟩⟩, ⟨.polynomial 33, [0], ⟨123, true, (27807/200000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (82409/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [58, 86, 99, 22, 9, 87], ⟨146, true, (145071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [57, 83, 92, 105, 102, 89, 69], ⟨457, true, (70677/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [57, 29, 101, 30, 10, 80, 73], ⟨156, true, (220649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [58, 30, 102, 31, 100, 8, 1], ⟨567, true, (4249/31250)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (4249/31250)⟩, ⟨156, true, (220649/1000000)⟩, ⟨457, true, (70677/500000)⟩, ⟨146, true, (145071/1000000)⟩, ⟨13, true, (82409/250000)⟩, ⟨123, true, (27807/200000)⟩, ⟨234, true, (27807/200000)⟩, ⟨136, true, (16887/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨567, true, (4249/31250)⟩, ⟨156, true, (220649/1000000)⟩, ⟨457, true, (70677/500000)⟩, ⟨146, true, (145071/1000000)⟩, ⟨13, true, (82409/250000)⟩, ⟨123, true, (27807/200000)⟩, ⟨136, true, (16887/50000)⟩, ⟨359, true, (282011/1000000)⟩, ⟨347, true, (358579/1000000)⟩, ⟨235, true, (289269/1000000)⟩, ⟨39, true, (375429/1000000)⟩, ⟨24, true, (302243/1000000)⟩, ⟨379, true, (6999/50000)⟩, ⟨68, true, (120813/1000000)⟩, ⟨157, true, (35909/250000)⟩, ⟨469, true, (102389/1000000)⟩, ⟨47, true, (61631/500000)⟩, ⟨56, true, (19551/125000)⟩, ⟨367, true, (7587/50000)⟩, ⟨147, true, (137777/1000000)⟩, ⟨346, true, (113839/1000000)⟩, ⟨36, true, (223779/1000000)⟩, ⟨158, false, (808378397773/1000000000000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨136, false, (139840649743/250000000000)⟩, ⟨358, false, (170513/500000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨349, false, (785056258711/1000000000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨235, false, (355757/500000)⟩, ⟨59, false, (315094381353/500000000000)⟩, ⟨58, false, (869329/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨14, false, (370519/500000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨25, false, (27398345937/40000000000)⟩, ⟨24, false, (41991236699/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (45546844161/250000000000)⟩, ⟨35, true, (329487/500000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 14, 15, 16, 17, 19, 21, 23, 24, 25, 28, 31, 32, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 72, 73, 74, 75, 76, 78, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 95, 98, 99, 100, 101, 103, 105, 106, 107, 108, 110, 111] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [37, 20, 69, 21, 67, 7, 47], ⟨569, true, (28077/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [36, 20, 66, 17, 68, 48, 46], ⟨579, true, (127581/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [36, 16, 67, 70, 77, 11, 7], ⟨237, true, (31943/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [37, 17, 68, 71, 14, 65, 64], ⟨247, true, (343707/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 18, 69, 72, 73, 53, 7], ⟨467, true, (12559/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [38, 49, 18, 22, 80, 14, 68], ⟨236, true, (30069/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [38, 4, 70, 74, 77, 16], ⟨37, true, (152651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [38, 60, 66, 1, 80, 0, 75], ⟨67, true, (25199/250000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (25199/250000)⟩, ⟨37, true, (152651/1000000)⟩, ⟨236, true, (30069/250000)⟩, ⟨467, true, (12559/125000)⟩, ⟨247, true, (343707/1000000)⟩, ⟨237, true, (31943/250000)⟩, ⟨579, true, (127581/1000000)⟩, ⟨569, true, (28077/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [36, 11, 14, 28, 83, 19, 82], ⟨26, true, (17407/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [37, 28, 61, 17, 66, 35], ⟨357, false, (629603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [38, 29, 62, 18, 35, 58, 32], ⟨578, false, (638347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [38, 26, 62, 31, 8, 7, 69], ⟨267, true, (63617/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [38, 13, 18, 65, 83, 16], ⟨36, true, (144777/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [3, 13, 31, 66, 68, 61, 59], ⟨468, true, (60237/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [38, 57, 32, 66, 18, 80], ⟨17, true, (12649/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [39, 58, 33, 67, 71, 18], ⟨147, true, (8719/62500)⟩⟩]
def state6 : List Endpoint := [⟨147, true, (8719/62500)⟩, ⟨17, true, (12649/125000)⟩, ⟨468, true, (60237/500000)⟩, ⟨36, true, (144777/500000)⟩, ⟨267, true, (63617/500000)⟩, ⟨578, false, (638347/1000000)⟩, ⟨357, false, (629603/1000000)⟩, ⟨26, true, (17407/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [40, 59, 34, 68, 70, 17], ⟨157, true, (15207/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [41, 60, 35, 69, 24, 62, 16], ⟨579, true, (132303/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [41, 60, 30, 70, 93, 92, 90], ⟨27, true, (7503/62500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [8, 60, 63, 19, 28, 16, 82], ⟨236, true, (6333/50000)⟩⟩, ⟨.polynomial 35, [15, 63], ⟨124, true, (350161/500000)⟩⟩, ⟨.polynomial 36, [16, 64], ⟨134, true, (350161/500000)⟩⟩, ⟨.polynomial 37, [22, 65], ⟨135, true, (367909/500000)⟩⟩, ⟨.polynomial 0, [14, 92, 83], ⟨24, true, (36007/100000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (36007/100000)⟩, ⟨135, true, (367909/500000)⟩, ⟨134, true, (350161/500000)⟩, ⟨124, true, (350161/500000)⟩, ⟨236, true, (6333/50000)⟩, ⟨27, true, (7503/62500)⟩, ⟨579, true, (132303/1000000)⟩, ⟨157, true, (15207/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨24, true, (36007/100000)⟩, ⟨135, true, (367909/500000)⟩, ⟨134, true, (350161/500000)⟩, ⟨124, true, (350161/500000)⟩, ⟨236, true, (6333/50000)⟩, ⟨27, true, (7503/62500)⟩, ⟨579, true, (132303/1000000)⟩, ⟨157, true, (15207/100000)⟩, ⟨147, true, (8719/62500)⟩, ⟨17, true, (12649/125000)⟩, ⟨468, true, (60237/500000)⟩, ⟨36, true, (144777/500000)⟩, ⟨267, true, (63617/500000)⟩, ⟨67, true, (25199/250000)⟩, ⟨467, true, (12559/125000)⟩, ⟨569, true, (28077/200000)⟩, ⟨567, true, (4249/31250)⟩, ⟨156, true, (220649/1000000)⟩, ⟨457, true, (70677/500000)⟩, ⟨13, true, (82409/250000)⟩, ⟨136, true, (16887/50000)⟩, ⟨47, true, (61631/500000)⟩, ⟨56, true, (19551/125000)⟩, ⟨367, true, (7587/50000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨136, false, (139840649743/250000000000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨235, false, (355757/500000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨25, false, (27398345937/40000000000)⟩, ⟨24, false, (41991236699/62500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (45546844161/250000000000)⟩, ⟨35, true, (329487/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 19, 23, 24, 25, 26, 28, 30, 40, 41, 42, 47, 48, 50, 52, 53, 54, 55, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 86, 87, 88, 92, 93, 94, 95, 98, 99] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [5, 55, 50], ⟨29, true, (4782/15625)⟩⟩, ⟨.polynomial 39, [22, 10, 9], ⟨14, true, (181979/500000)⟩⟩, ⟨.polynomial 40, [58, 11, 9], ⟨15, true, (173131/500000)⟩⟩, ⟨.polynomial 41, [59, 58, 9], ⟨59, true, (318303/1000000)⟩⟩, ⟨.polynomial 42, [13, 17, 43], ⟨16, true, (73747/250000)⟩⟩, ⟨.polynomial 43, [9, 56, 52], ⟨235, true, (15633/50000)⟩⟩, ⟨.polynomial 44, [53, 29, 22], ⟨357, true, (95177/250000)⟩⟩, ⟨.polynomial 45, [54, 52, 22], ⟨359, true, (65277/200000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (65277/200000)⟩, ⟨357, true, (95177/250000)⟩, ⟨235, true, (15633/50000)⟩, ⟨16, true, (73747/250000)⟩, ⟨59, true, (318303/1000000)⟩, ⟨15, true, (173131/500000)⟩, ⟨14, true, (181979/500000)⟩, ⟨29, true, (4782/15625)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [22, 18, 45], ⟨478, true, (156973/500000)⟩⟩, ⟨.polynomial 47, [70, 10, 28, 3, 41], ⟨123, true, (24513/125000)⟩⟩, ⟨.polynomial 48, [69, 56, 29, 3, 36], ⟨37, true, (106791/500000)⟩⟩, ⟨.polynomial 49, [5, 31, 1, 58, 37], ⟨236, true, (28321/200000)⟩⟩, ⟨.polynomial 7, [61, 32, 14, 59, 38], ⟨346, true, (122941/1000000)⟩⟩, ⟨.polynomial 8, [11, 65, 70, 16, 49], ⟨146, true, (147319/1000000)⟩⟩, ⟨.polynomial 50, [33, 53, 9, 60, 39], ⟨17, true, (2077/20000)⟩⟩, ⟨.polynomial 51, [5, 23, 18, 61, 42], ⟨127, true, (53049/500000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (53049/500000)⟩, ⟨17, true, (2077/20000)⟩, ⟨146, true, (147319/1000000)⟩, ⟨346, true, (122941/1000000)⟩, ⟨236, true, (28321/200000)⟩, ⟨37, true, (106791/500000)⟩, ⟨123, true, (24513/125000)⟩, ⟨478, true, (156973/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 10, [18, 55, 62, 2, 41], ⟨147, true, (140929/1000000)⟩⟩, ⟨.polynomial 52, [18, 56, 63, 34, 42], ⟨157, true, (79511/500000)⟩⟩, ⟨.polynomial 13, [38, 74, 57, 77, 64, 40, 49], ⟨367, true, (165483/1000000)⟩⟩, ⟨.polynomial 53, [19, 39, 71, 38, 76, 9, 46], ⟨26, true, (195597/1000000)⟩⟩, ⟨.polynomial 54, [70, 39, 75, 10, 19, 66, 44], ⟨27, true, (120961/1000000)⟩⟩, ⟨.polynomial 55, [79, 41, 64, 40, 78, 22, 48], ⟨56, true, (184257/1000000)⟩⟩, ⟨.polynomial 56, [80, 68, 40, 41, 78, 24, 48], ⟨47, true, (36783/250000)⟩⟩, ⟨.polynomial 57, [1, 69, 39, 42, 79, 43, 49], ⟨67, true, (106763/1000000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (106763/1000000)⟩, ⟨47, true, (36783/250000)⟩, ⟨56, true, (184257/1000000)⟩, ⟨27, true, (120961/1000000)⟩, ⟨26, true, (195597/1000000)⟩, ⟨367, true, (165483/1000000)⟩, ⟨157, true, (79511/500000)⟩, ⟨147, true, (140929/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [25, 81, 21, 11, 43, 67, 56], ⟨146, true, (2531/15625)⟩⟩, ⟨.polynomial 22, [86, 31, 19, 80, 84, 75, 60], ⟨379, true, (74943/500000)⟩⟩, ⟨.polynomial 23, [6, 83, 78], ⟨24, true, (381597/1000000)⟩⟩, ⟨.polynomial 59, [6, 82, 77], ⟨29, true, (306961/1000000)⟩⟩, ⟨.polynomial 26, [84, 13, 10], ⟨15, true, (11121/31250)⟩⟩, ⟨.polynomial 60, [14, 5, 68], ⟨16, true, (303613/1000000)⟩⟩, ⟨.polynomial 27, [18, 81, 77], ⟨235, true, (65521/200000)⟩⟩, ⟨.polynomial 61, [15, 43, 70], ⟨126, true, (81583/250000)⟩⟩]
def state11 : List Endpoint := [⟨126, true, (81583/250000)⟩, ⟨235, true, (65521/200000)⟩, ⟨16, true, (303613/1000000)⟩, ⟨15, true, (11121/31250)⟩, ⟨29, true, (306961/1000000)⟩, ⟨24, true, (381597/1000000)⟩, ⟨379, true, (74943/500000)⟩, ⟨146, true, (2531/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨126, true, (81583/250000)⟩, ⟨235, true, (65521/200000)⟩, ⟨16, true, (303613/1000000)⟩, ⟨15, true, (11121/31250)⟩, ⟨29, true, (306961/1000000)⟩, ⟨24, true, (381597/1000000)⟩, ⟨379, true, (74943/500000)⟩, ⟨146, true, (2531/15625)⟩, ⟨47, true, (36783/250000)⟩, ⟨56, true, (184257/1000000)⟩, ⟨27, true, (120961/1000000)⟩, ⟨26, true, (195597/1000000)⟩, ⟨367, true, (165483/1000000)⟩, ⟨157, true, (79511/500000)⟩, ⟨147, true, (140929/1000000)⟩, ⟨17, true, (2077/20000)⟩, ⟨346, true, (122941/1000000)⟩, ⟨236, true, (28321/200000)⟩, ⟨37, true, (106791/500000)⟩, ⟨123, true, (24513/125000)⟩, ⟨478, true, (156973/500000)⟩, ⟨359, true, (65277/200000)⟩, ⟨59, true, (318303/1000000)⟩, ⟨135, true, (367909/500000)⟩, ⟨134, true, (350161/500000)⟩, ⟨36, true, (144777/500000)⟩, ⟨567, true, (4249/31250)⟩, ⟨457, true, (70677/500000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨235, false, (355757/500000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 28, 33, 34, 43, 48, 50, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [30, 47, 14], ⟨347, false, (31889/50000)⟩⟩, ⟨.polynomial 63, [30, 48, 14], ⟨357, false, (622487/1000000)⟩⟩, ⟨.polynomial 29, [50, 14, 28], ⟨357, true, (394451/1000000)⟩⟩, ⟨.polynomial 31, [50, 15, 43], ⟨136, true, (351483/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (11121/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [41, 21, 63, 30, 62, 2, 32], ⟨567, true, (361/2500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [42, 22, 64, 31, 28, 27, 48], ⟨569, true, (153409/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 20, 22, 64, 18, 59, 7], ⟨267, true, (151661/1000000)⟩⟩]
def state12 : List Endpoint := [⟨267, true, (151661/1000000)⟩, ⟨569, true, (153409/1000000)⟩, ⟨567, true, (361/2500)⟩, ⟨13, true, (11121/31250)⟩, ⟨136, true, (351483/1000000)⟩, ⟨357, true, (394451/1000000)⟩, ⟨357, false, (622487/1000000)⟩, ⟨347, false, (31889/50000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 21, 23, 65, 66, 52, 15], ⟨467, true, (102899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [42, 57, 61, 26, 19, 27, 66], ⟨67, true, (22483/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [40, 17, 6, 26, 71, 15, 70], ⟨26, true, (41873/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [10, 2, 23, 27, 34, 56, 24], ⟨156, true, (29029/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [41, 0, 8, 60, 71, 7], ⟨36, true, (3027/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [42, 1, 9, 61, 14, 32], ⟨236, true, (6101/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [43, 2, 10, 62, 43], ⟨136, false, (549277/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [13, 9, 27, 63, 64, 58, 35], ⟨468, true, (126009/1000000)⟩⟩]
def state13 : List Endpoint := [⟨468, true, (126009/1000000)⟩, ⟨136, false, (549277/1000000)⟩, ⟨236, true, (6101/40000)⟩, ⟨36, true, (3027/10000)⟩, ⟨156, true, (29029/125000)⟩, ⟨26, true, (41873/200000)⟩, ⟨67, true, (22483/200000)⟩, ⟨467, true, (102899/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 56, 28, 63, 11, 18], ⟨17, true, (111659/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [2, 57, 29, 64, 41, 24], ⟨147, true, (73/500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [3, 58, 30, 65, 41, 6], ⟨157, true, (163903/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [4, 59, 31, 66, 40, 60, 12], ⟨579, true, (142743/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [48, 59, 26, 67, 81, 80, 24], ⟨27, true, (62057/500000)⟩⟩, ⟨.polynomial 35, [12, 61], ⟨124, true, (702749/1000000)⟩⟩, ⟨.polynomial 36, [13, 62], ⟨134, true, (702749/1000000)⟩⟩, ⟨.polynomial 37, [17, 63], ⟨135, true, (2977/4000)⟩⟩]
def state14 : List Endpoint := [⟨135, true, (2977/4000)⟩, ⟨134, true, (702749/1000000)⟩, ⟨124, true, (702749/1000000)⟩, ⟨27, true, (62057/500000)⟩, ⟨579, true, (142743/1000000)⟩, ⟨157, true, (163903/1000000)⟩, ⟨147, true, (73/500)⟩, ⟨17, true, (111659/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 0, [13, 82, 77], ⟨24, true, (79073/200000)⟩⟩, ⟨.polynomial 38, [4, 81, 76], ⟨29, true, (155057/500000)⟩⟩, ⟨.polynomial 39, [34, 9, 8], ⟨14, true, (404791/1000000)⟩⟩, ⟨.polynomial 40, [84, 10, 8], ⟨15, true, (184281/500000)⟩⟩, ⟨.polynomial 41, [85, 84, 8], ⟨59, true, (328743/1000000)⟩⟩, ⟨.polynomial 42, [12, 19, 69], ⟨16, true, (158537/500000)⟩⟩, ⟨.polynomial 43, [16, 82, 78], ⟨235, true, (13541/40000)⟩⟩, ⟨.polynomial 45, [79, 77, 24], ⟨359, true, (339409/1000000)⟩⟩]
def state15 : List Endpoint := [⟨359, true, (339409/1000000)⟩, ⟨235, true, (13541/40000)⟩, ⟨16, true, (158537/500000)⟩, ⟨59, true, (328743/1000000)⟩, ⟨15, true, (184281/500000)⟩, ⟨14, true, (404791/1000000)⟩, ⟨29, true, (155057/500000)⟩, ⟨24, true, (79073/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨359, true, (339409/1000000)⟩, ⟨235, true, (13541/40000)⟩, ⟨16, true, (158537/500000)⟩, ⟨59, true, (328743/1000000)⟩, ⟨15, true, (184281/500000)⟩, ⟨14, true, (404791/1000000)⟩, ⟨29, true, (155057/500000)⟩, ⟨24, true, (79073/200000)⟩, ⟨135, true, (2977/4000)⟩, ⟨134, true, (702749/1000000)⟩, ⟨124, true, (702749/1000000)⟩, ⟨147, true, (73/500)⟩, ⟨468, true, (126009/1000000)⟩, ⟨136, false, (549277/1000000)⟩, ⟨36, true, (3027/10000)⟩, ⟨156, true, (29029/125000)⟩, ⟨467, true, (102899/1000000)⟩, ⟨267, true, (151661/1000000)⟩, ⟨567, true, (361/2500)⟩, ⟨13, true, (11121/31250)⟩, ⟨136, true, (351483/1000000)⟩, ⟨146, true, (2531/15625)⟩, ⟨56, true, (184257/1000000)⟩, ⟨457, true, (70677/500000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 17, 19, 20, 23, 24, 26, 27, 28, 39, 41, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [16, 12, 33], ⟨478, true, (80477/250000)⟩⟩, ⟨.polynomial 47, [57, 9, 20, 2, 31], ⟨123, true, (108453/500000)⟩⟩, ⟨.polynomial 49, [3, 22, 0, 45, 27], ⟨236, true, (159127/1000000)⟩⟩, ⟨.polynomial 7, [48, 23, 12, 46, 28], ⟨346, true, (125171/1000000)⟩⟩, ⟨.polynomial 64, [11, 44, 9, 53, 32], ⟨45, true, (5867/31250)⟩⟩, ⟨.polynomial 50, [24, 40, 7, 47, 18], ⟨17, true, (56969/500000)⟩⟩, ⟨.polynomial 51, [4, 17, 16, 48, 32], ⟨127, true, (111303/1000000)⟩⟩, ⟨.polynomial 10, [16, 42, 49, 28, 20], ⟨147, true, (14641/100000)⟩⟩]
def state16 : List Endpoint := [⟨147, true, (14641/100000)⟩, ⟨127, true, (111303/1000000)⟩, ⟨17, true, (56969/500000)⟩, ⟨45, true, (5867/31250)⟩, ⟨346, true, (125171/1000000)⟩, ⟨236, true, (159127/1000000)⟩, ⟨123, true, (108453/500000)⟩, ⟨478, true, (80477/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 52, [16, 43, 50, 23, 21], ⟨157, true, (165331/1000000)⟩⟩, ⟨.polynomial 13, [29, 61, 44, 63, 51, 31, 38], ⟨367, true, (171451/1000000)⟩⟩, ⟨.polynomial 53, [17, 30, 58, 29, 63, 8, 36], ⟨26, true, (220523/1000000)⟩⟩, ⟨.polynomial 54, [57, 30, 62, 9, 17, 53, 35], ⟨27, true, (128393/1000000)⟩⟩, ⟨.polynomial 55, [7, 32, 51, 31, 65, 20, 38], ⟨56, true, (193069/1000000)⟩⟩, ⟨.polynomial 56, [8, 55, 36, 32, 65, 22, 38], ⟨47, true, (76111/500000)⟩⟩, ⟨.polynomial 57, [1, 56, 32, 33, 66, 34, 39], ⟨67, true, (1823/15625)⟩⟩, ⟨.polynomial 58, [23, 68, 19, 11, 34, 54, 45], ⟨146, true, (84873/500000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (84873/500000)⟩, ⟨67, true, (1823/15625)⟩, ⟨47, true, (76111/500000)⟩, ⟨56, true, (193069/1000000)⟩, ⟨27, true, (128393/1000000)⟩, ⟨26, true, (220523/1000000)⟩, ⟨367, true, (171451/1000000)⟩, ⟨157, true, (165331/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 23, [5, 69, 64], ⟨24, true, (406523/1000000)⟩⟩, ⟨.polynomial 59, [5, 68, 63], ⟨29, true, (314393/1000000)⟩⟩, ⟨.polynomial 26, [70, 12, 9], ⟨15, true, (372269/1000000)⟩⟩, ⟨.polynomial 60, [13, 4, 54], ⟨16, true, (32361/100000)⟩⟩, ⟨.polynomial 27, [17, 67, 63], ⟨235, true, (345127/1000000)⟩⟩, ⟨.polynomial 61, [14, 38, 56], ⟨126, true, (88991/250000)⟩⟩, ⟨.polynomial 62, [48, 64, 14], ⟨347, false, (632299/1000000)⟩⟩, ⟨.polynomial 63, [48, 65, 14], ⟨357, false, (308089/500000)⟩⟩]
def state18 : List Endpoint := [⟨357, false, (308089/500000)⟩, ⟨347, false, (632299/1000000)⟩, ⟨126, true, (88991/250000)⟩, ⟨235, true, (345127/1000000)⟩, ⟨16, true, (32361/100000)⟩, ⟨15, true, (372269/1000000)⟩, ⟨29, true, (314393/1000000)⟩, ⟨24, true, (406523/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [67, 14, 42], ⟨357, true, (408851/1000000)⟩⟩, ⟨.polynomial 31, [67, 15, 60], ⟨136, true, (357451/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨13, true, (372269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [59, 73, 78, 15, 22, 76, 64], ⟨457, true, (142331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 24, 81, 42, 80, 3, 0], ⟨567, true, (147177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [60, 25, 82, 43, 32, 29, 66], ⟨569, true, (78551/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [59, 21, 24, 82, 19, 77, 8], ⟨267, true, (163271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 22, 25, 83, 84, 70, 15], ⟨467, true, (104013/1000000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (104013/1000000)⟩, ⟨267, true, (163271/1000000)⟩, ⟨569, true, (78551/500000)⟩, ⟨567, true, (147177/1000000)⟩, ⟨457, true, (142331/1000000)⟩, ⟨13, true, (372269/1000000)⟩, ⟨136, true, (357451/1000000)⟩, ⟨357, true, (408851/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [59, 66, 78, 25, 11, 40, 32], ⟨357, true, (414401/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [59, 17, 7, 29, 89, 16, 88], ⟨26, true, (110781/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [11, 2, 24, 30, 42, 74, 25], ⟨156, true, (59237/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [60, 0, 9, 78, 89, 8], ⟨36, true, (308941/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [61, 1, 10, 79, 15, 34], ⟨236, true, (32827/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [62, 2, 11, 80, 62], ⟨136, false, (544561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [14, 9, 28, 81, 82, 76, 37], ⟨468, true, (127549/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [1, 74, 29, 81, 12, 19], ⟨17, true, (59421/500000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (59421/500000)⟩, ⟨468, true, (127549/1000000)⟩, ⟨136, false, (544561/1000000)⟩, ⟨236, true, (32827/200000)⟩, ⟨36, true, (308941/1000000)⟩, ⟨156, true, (59237/250000)⟩, ⟨26, true, (110781/500000)⟩, ⟨357, true, (414401/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨17, true, (59421/500000)⟩, ⟨468, true, (127549/1000000)⟩, ⟨136, false, (544561/1000000)⟩, ⟨236, true, (32827/200000)⟩, ⟨36, true, (308941/1000000)⟩, ⟨156, true, (59237/250000)⟩, ⟨26, true, (110781/500000)⟩, ⟨357, true, (414401/1000000)⟩, ⟨467, true, (104013/1000000)⟩, ⟨267, true, (163271/1000000)⟩, ⟨569, true, (78551/500000)⟩, ⟨567, true, (147177/1000000)⟩, ⟨457, true, (142331/1000000)⟩, ⟨13, true, (372269/1000000)⟩, ⟨136, true, (357451/1000000)⟩, ⟨29, true, (314393/1000000)⟩, ⟨146, true, (84873/500000)⟩, ⟨67, true, (1823/15625)⟩, ⟨47, true, (76111/500000)⟩, ⟨56, true, (193069/1000000)⟩, ⟨367, true, (171451/1000000)⟩, ⟨359, true, (339409/1000000)⟩, ⟨135, true, (2977/4000)⟩, ⟨134, true, (702749/1000000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22, 24, 25, 26, 27, 30, 40, 48, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [2, 35, 20, 42, 23, 16], ⟨147, true, (37251/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [3, 36, 21, 43, 23, 6], ⟨157, true, (10473/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [4, 37, 22, 44, 23, 38, 12], ⟨579, true, (36507/250000)⟩⟩, ⟨.polynomial 35, [11, 38], ⟨124, true, (703863/1000000)⟩⟩, ⟨.polynomial 36, [12, 39], ⟨134, true, (703863/1000000)⟩⟩, ⟨.polynomial 37, [16, 40], ⟨135, true, (747027/1000000)⟩⟩, ⟨.polynomial 0, [12, 59, 54], ⟨24, true, (203781/500000)⟩⟩, ⟨.polynomial 39, [25, 7, 6], ⟨14, true, (105017/250000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (105017/250000)⟩, ⟨24, true, (203781/500000)⟩, ⟨135, true, (747027/1000000)⟩, ⟨134, true, (703863/1000000)⟩, ⟨124, true, (703863/1000000)⟩, ⟨579, true, (36507/250000)⟩, ⟨157, true, (10473/62500)⟩, ⟨147, true, (37251/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [60, 8, 6], ⟨15, true, (37941/100000)⟩⟩, ⟨.polynomial 41, [61, 60, 6], ⟨59, true, (83007/250000)⟩⟩, ⟨.polynomial 42, [10, 27, 45], ⟨16, true, (164257/500000)⟩⟩, ⟨.polynomial 43, [14, 58, 54], ⟨235, true, (70027/200000)⟩⟩, ⟨.polynomial 45, [55, 53, 22], ⟨359, true, (171551/500000)⟩⟩, ⟨.polynomial 46, [21, 14, 46], ⟨478, true, (162281/500000)⟩⟩, ⟨.polynomial 47, [69, 8, 27, 2, 44], ⟨123, true, (228491/1000000)⟩⟩, ⟨.polynomial 49, [3, 29, 0, 58, 40], ⟨236, true, (83707/500000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (83707/500000)⟩, ⟨123, true, (228491/1000000)⟩, ⟨478, true, (162281/500000)⟩, ⟨359, true, (171551/500000)⟩, ⟨235, true, (70027/200000)⟩, ⟨16, true, (164257/500000)⟩, ⟨59, true, (83007/250000)⟩, ⟨15, true, (37941/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [61, 30, 11, 59, 41], ⟨346, true, (63073/500000)⟩⟩, ⟨.polynomial 64, [10, 57, 9, 66, 45], ⟨45, true, (48607/250000)⟩⟩, ⟨.polynomial 50, [31, 53, 7, 60, 20], ⟨17, true, (119679/1000000)⟩⟩, ⟨.polynomial 51, [4, 18, 15, 61, 45], ⟨127, true, (114149/1000000)⟩⟩, ⟨.polynomial 10, [15, 55, 62, 36, 22], ⟨147, true, (74597/500000)⟩⟩, ⟨.polynomial 52, [15, 56, 63, 26, 23], ⟨157, true, (168043/1000000)⟩⟩, ⟨.polynomial 13, [36, 74, 57, 76, 64, 41, 51], ⟨367, true, (43393/250000)⟩⟩, ⟨.polynomial 53, [16, 37, 71, 36, 76, 8, 49], ⟨26, true, (231217/1000000)⟩⟩]
def state23 : List Endpoint := [⟨26, true, (231217/1000000)⟩, ⟨367, true, (43393/250000)⟩, ⟨157, true, (168043/1000000)⟩, ⟨147, true, (74597/500000)⟩, ⟨127, true, (114149/1000000)⟩, ⟨17, true, (119679/1000000)⟩, ⟨45, true, (48607/250000)⟩, ⟨346, true, (63073/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 54, [70, 37, 75, 9, 39, 66, 48], ⟨27, true, (33271/250000)⟩⟩, ⟨.polynomial 55, [7, 39, 64, 38, 78, 19, 51], ⟨56, true, (199141/1000000)⟩⟩, ⟨.polynomial 56, [8, 68, 38, 39, 78, 21, 51], ⟨47, true, (156117/1000000)⟩⟩, ⟨.polynomial 57, [1, 69, 38, 40, 79, 41, 52], ⟨67, true, (60921/500000)⟩⟩, ⟨.polynomial 58, [22, 81, 19, 11, 41, 67, 58], ⟨146, true, (173761/1000000)⟩⟩, ⟨.polynomial 23, [5, 82, 77], ⟨24, true, (417217/1000000)⟩⟩, ⟨.polynomial 59, [5, 81, 76], ⟨29, true, (79771/250000)⟩⟩, ⟨.polynomial 26, [83, 12, 9], ⟨15, true, (190361/500000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (190361/500000)⟩, ⟨29, true, (79771/250000)⟩, ⟨24, true, (417217/1000000)⟩, ⟨146, true, (173761/1000000)⟩, ⟨67, true, (60921/500000)⟩, ⟨47, true, (156117/1000000)⟩, ⟨56, true, (199141/1000000)⟩, ⟨27, true, (33271/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 60, [13, 4, 67], ⟨16, true, (334521/1000000)⟩⟩, ⟨.polynomial 27, [17, 80, 76], ⟨235, true, (176707/500000)⟩⟩, ⟨.polynomial 61, [14, 43, 69], ⟨126, true, (18521/50000)⟩⟩, ⟨.polynomial 62, [61, 77, 14], ⟨347, false, (125903/200000)⟩⟩, ⟨.polynomial 63, [61, 78, 14], ⟨357, false, (306733/500000)⟩⟩, ⟨.polynomial 31, [79, 14, 72], ⟨136, true, (89893/250000)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (190361/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [71, 85, 90, 14, 21, 88, 76], ⟨457, true, (28701/200000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (28701/200000)⟩, ⟨13, true, (190361/500000)⟩, ⟨136, true, (89893/250000)⟩, ⟨357, false, (306733/500000)⟩, ⟨347, false, (125903/200000)⟩, ⟨126, true, (18521/50000)⟩, ⟨235, true, (176707/500000)⟩, ⟨16, true, (334521/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨457, true, (28701/200000)⟩, ⟨13, true, (190361/500000)⟩, ⟨136, true, (89893/250000)⟩, ⟨357, false, (306733/500000)⟩, ⟨347, false, (125903/200000)⟩, ⟨126, true, (18521/50000)⟩, ⟨235, true, (176707/500000)⟩, ⟨16, true, (334521/1000000)⟩, ⟨29, true, (79771/250000)⟩, ⟨24, true, (417217/1000000)⟩, ⟨146, true, (173761/1000000)⟩, ⟨67, true, (60921/500000)⟩, ⟨47, true, (156117/1000000)⟩, ⟨56, true, (199141/1000000)⟩, ⟨26, true, (231217/1000000)⟩, ⟨367, true, (43393/250000)⟩, ⟨157, true, (168043/1000000)⟩, ⟨127, true, (114149/1000000)⟩, ⟨17, true, (119679/1000000)⟩, ⟨346, true, (63073/500000)⟩, ⟨123, true, (228491/1000000)⟩, ⟨478, true, (162281/500000)⟩, ⟨359, true, (171551/500000)⟩, ⟨59, true, (83007/250000)⟩, ⟨135, true, (747027/1000000)⟩, ⟨134, true, (703863/1000000)⟩, ⟨36, true, (308941/1000000)⟩, ⟨357, true, (414401/1000000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 25, 26, 27, 30, 34, 35, 44, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [35, 19, 57, 26, 56, 27, 0], ⟨567, true, (37157/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [36, 20, 58, 27, 24, 23, 42], ⟨569, true, (15831/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [36, 49, 15, 28, 3, 31], ⟨136, false, (13547/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [36, 19, 21, 59, 17, 54, 8], ⟨267, true, (42163/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 20, 22, 60, 61, 47, 14], ⟨467, true, (104589/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [36, 43, 55, 22, 11, 29, 27], ⟨357, true, (209383/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [10, 1, 21, 25, 30, 50, 22], ⟨156, true, (119527/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [36, 0, 9, 54, 65, 8], ⟨36, true, (155719/500000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (155719/500000)⟩, ⟨156, true, (119527/500000)⟩, ⟨357, true, (209383/500000)⟩, ⟨467, true, (104589/1000000)⟩, ⟨267, true, (42163/250000)⟩, ⟨136, false, (13547/25000)⟩, ⟨569, true, (15831/100000)⟩, ⟨567, true, (37157/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [37, 1, 10, 55, 14, 28], ⟨236, true, (42403/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 8, 24, 56, 57, 51, 30], ⟨468, true, (16013/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 49, 25, 56, 11, 17], ⟨17, true, (122753/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 50, 26, 57, 36, 21], ⟨147, true, (150621/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 51, 27, 58, 36, 5], ⟨157, true, (33847/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 52, 28, 59, 35, 53, 11], ⟨579, true, (36783/250000)⟩⟩, ⟨.polynomial 35, [9, 53], ⟨124, true, (704439/1000000)⟩⟩, ⟨.polynomial 36, [10, 54], ⟨134, true, (704439/1000000)⟩⟩]
def state27 : List Endpoint := [⟨134, true, (704439/1000000)⟩, ⟨124, true, (704439/1000000)⟩, ⟨579, true, (36783/250000)⟩, ⟨157, true, (33847/200000)⟩, ⟨147, true, (150621/1000000)⟩, ⟨17, true, (122753/1000000)⟩, ⟨468, true, (16013/125000)⟩, ⟨236, true, (42403/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [15, 55], ⟨135, true, (374239/500000)⟩⟩, ⟨.polynomial 39, [29, 6, 5], ⟨14, true, (429491/1000000)⟩⟩, ⟨.polynomial 40, [74, 7, 5], ⟨15, true, (96247/250000)⟩⟩, ⟨.polynomial 41, [75, 74, 5], ⟨59, true, (83283/250000)⟩⟩, ⟨.polynomial 42, [9, 31, 59], ⟨16, true, (67519/200000)⟩⟩, ⟨.polynomial 43, [12, 72, 68], ⟨235, true, (88903/250000)⟩⟩, ⟨.polynomial 45, [69, 67, 20], ⟨359, true, (34431/100000)⟩⟩, ⟨.polynomial 46, [18, 13, 60], ⟨478, true, (325693/1000000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (325693/1000000)⟩, ⟨359, true, (34431/100000)⟩, ⟨235, true, (88903/250000)⟩, ⟨16, true, (67519/200000)⟩, ⟨59, true, (83283/250000)⟩, ⟨15, true, (96247/250000)⟩, ⟨14, true, (429491/1000000)⟩, ⟨135, true, (374239/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [83, 7, 25, 2, 58], ⟨123, true, (117207/500000)⟩⟩, ⟨.polynomial 49, [3, 27, 0, 72, 54], ⟨236, true, (34229/200000)⟩⟩, ⟨.polynomial 7, [75, 28, 10, 73, 55], ⟨346, true, (126511/1000000)⟩⟩, ⟨.polynomial 64, [36, 71, 9, 80, 59], ⟨45, true, (39773/200000)⟩⟩, ⟨.polynomial 50, [29, 67, 7, 74, 25], ⟨17, true, (1541/12500)⟩⟩, ⟨.polynomial 51, [4, 17, 14, 75, 59], ⟨127, true, (57829/500000)⟩⟩, ⟨.polynomial 10, [14, 69, 76, 40, 27], ⟨147, true, (471/3125)⟩⟩, ⟨.polynomial 52, [14, 70, 77, 24, 28], ⟨157, true, (42371/250000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (42371/250000)⟩, ⟨147, true, (471/3125)⟩, ⟨127, true, (57829/500000)⟩, ⟨17, true, (1541/12500)⟩, ⟨45, true, (39773/200000)⟩, ⟨346, true, (126511/1000000)⟩, ⟨236, true, (34229/200000)⟩, ⟨123, true, (117207/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨157, true, (42371/250000)⟩, ⟨147, true, (471/3125)⟩, ⟨127, true, (57829/500000)⟩, ⟨17, true, (1541/12500)⟩, ⟨45, true, (39773/200000)⟩, ⟨346, true, (126511/1000000)⟩, ⟨236, true, (34229/200000)⟩, ⟨123, true, (117207/500000)⟩, ⟨478, true, (325693/1000000)⟩, ⟨359, true, (34431/100000)⟩, ⟨59, true, (83283/250000)⟩, ⟨15, true, (96247/250000)⟩, ⟨135, true, (374239/500000)⟩, ⟨134, true, (704439/1000000)⟩, ⟨36, true, (155719/500000)⟩, ⟨357, true, (209383/500000)⟩, ⟨267, true, (42163/250000)⟩, ⟨567, true, (37157/250000)⟩, ⟨457, true, (28701/200000)⟩, ⟨13, true, (190361/500000)⟩, ⟨136, true, (89893/250000)⟩, ⟨29, true, (79771/250000)⟩, ⟨24, true, (417217/1000000)⟩, ⟨56, true, (199141/1000000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 24, 26, 28, 31, 32, 33, 34, 40, 41, 45, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 13, [20, 52, 35, 54, 42, 23, 29], ⟨367, true, (43687/250000)⟩⟩, ⟨.polynomial 53, [23, 21, 49, 20, 54, 8, 27], ⟨26, true, (9509/40000)⟩⟩, ⟨.polynomial 54, [48, 21, 53, 9, 23, 44, 26], ⟨27, true, (135857/1000000)⟩⟩, ⟨.polynomial 55, [7, 23, 42, 22, 56, 15, 29], ⟨56, true, (81/400)⟩⟩, ⟨.polynomial 56, [8, 46, 22, 23, 56, 17, 29], ⟨47, true, (158537/1000000)⟩⟩, ⟨.polynomial 57, [1, 47, 22, 24, 57, 25, 30], ⟨67, true, (124479/1000000)⟩⟩, ⟨.polynomial 58, [18, 59, 17, 11, 25, 45, 36], ⟨146, true, (175779/1000000)⟩⟩, ⟨.polynomial 23, [5, 60, 55], ⟨24, true, (16949/40000)⟩⟩]
def state30 : List Endpoint := [⟨24, true, (16949/40000)⟩, ⟨146, true, (175779/1000000)⟩, ⟨67, true, (124479/1000000)⟩, ⟨47, true, (158537/1000000)⟩, ⟨56, true, (81/400)⟩, ⟨27, true, (135857/1000000)⟩, ⟨26, true, (9509/40000)⟩, ⟨367, true, (43687/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [5, 59, 54], ⟨29, true, (321857/1000000)⟩⟩, ⟨.polynomial 26, [61, 12, 9], ⟨15, true, (96441/250000)⟩⟩, ⟨.polynomial 60, [13, 4, 45], ⟨16, true, (340759/1000000)⟩⟩, ⟨.polynomial 27, [17, 58, 54], ⟨235, true, (71429/200000)⟩⟩, ⟨.polynomial 61, [14, 28, 47], ⟨126, true, (37731/100000)⟩⟩, ⟨.polynomial 62, [39, 55, 14], ⟨347, false, (627989/1000000)⟩⟩, ⟨.polynomial 63, [39, 56, 14], ⟨357, false, (24481/40000)⟩⟩, ⟨.polynomial 31, [57, 14, 50], ⟨136, true, (90187/250000)⟩⟩]
def state31 : List Endpoint := [⟨136, true, (90187/250000)⟩, ⟨357, false, (24481/40000)⟩, ⟨347, false, (627989/1000000)⟩, ⟨126, true, (37731/100000)⟩, ⟨235, true, (71429/200000)⟩, ⟨16, true, (340759/1000000)⟩, ⟨15, true, (96441/250000)⟩, ⟨29, true, (321857/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 34, [6], ⟨13, true, (96441/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [49, 63, 68, 14, 21, 66, 54], ⟨457, true, (28857/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [49, 23, 71, 32, 70, 33, 0], ⟨567, true, (5983/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [50, 24, 72, 33, 29, 28, 56], ⟨569, true, (6349/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [50, 63, 16, 34, 3, 45], ⟨136, false, (107597/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 21, 24, 73, 19, 68, 8], ⟨267, true, (171651/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 22, 25, 74, 75, 61, 15], ⟨467, true, (104879/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [50, 57, 69, 25, 11, 35, 32], ⟨357, true, (420479/1000000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (420479/1000000)⟩, ⟨467, true, (104879/1000000)⟩, ⟨267, true, (171651/1000000)⟩, ⟨136, false, (107597/200000)⟩, ⟨569, true, (6349/40000)⟩, ⟨567, true, (5983/40000)⟩, ⟨457, true, (28857/200000)⟩, ⟨13, true, (96441/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [10, 1, 23, 29, 36, 64, 24], ⟨156, true, (48033/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [50, 0, 9, 68, 79, 8], ⟨36, true, (15643/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [51, 1, 10, 69, 14, 33], ⟨236, true, (5383/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 8, 26, 70, 71, 65, 35], ⟨468, true, (64179/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 63, 27, 70, 11, 17], ⟨17, true, (15699/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 64, 28, 71, 42, 22], ⟨147, true, (951/6250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 65, 29, 72, 42, 5], ⟨157, true, (21363/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 66, 30, 73, 40, 67, 11], ⟨579, true, (36951/250000)⟩⟩]
def state33 : List Endpoint := [⟨579, true, (36951/250000)⟩, ⟨157, true, (21363/125000)⟩, ⟨147, true, (951/6250)⟩, ⟨17, true, (15699/125000)⟩, ⟨468, true, (64179/500000)⟩, ⟨236, true, (5383/31250)⟩, ⟨36, true, (15643/50000)⟩, ⟨156, true, (48033/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨579, true, (36951/250000)⟩, ⟨157, true, (21363/125000)⟩, ⟨147, true, (951/6250)⟩, ⟨17, true, (15699/125000)⟩, ⟨468, true, (64179/500000)⟩, ⟨236, true, (5383/31250)⟩, ⟨36, true, (15643/50000)⟩, ⟨156, true, (48033/200000)⟩, ⟨357, true, (420479/1000000)⟩, ⟨467, true, (104879/1000000)⟩, ⟨267, true, (171651/1000000)⟩, ⟨136, false, (107597/200000)⟩, ⟨569, true, (6349/40000)⟩, ⟨567, true, (5983/40000)⟩, ⟨457, true, (28857/200000)⟩, ⟨13, true, (96441/250000)⟩, ⟨136, true, (90187/250000)⟩, ⟨29, true, (321857/1000000)⟩, ⟨24, true, (16949/40000)⟩, ⟨146, true, (175779/1000000)⟩, ⟨67, true, (124479/1000000)⟩, ⟨47, true, (158537/1000000)⟩, ⟨56, true, (81/400)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [9, 34], ⟨124, true, (704729/1000000)⟩⟩, ⟨.polynomial 36, [10, 35], ⟨134, true, (704729/1000000)⟩⟩, ⟨.polynomial 37, [15, 36], ⟨135, true, (29977/40000)⟩⟩, ⟨.polynomial 39, [24, 6, 5], ⟨14, true, (436289/1000000)⟩⟩, ⟨.polynomial 40, [55, 7, 5], ⟨15, true, (48687/125000)⟩⟩, ⟨.polynomial 41, [56, 55, 5], ⟨59, true, (83451/250000)⟩⟩, ⟨.polynomial 42, [9, 26, 40], ⟨16, true, (343071/1000000)⟩⟩, ⟨.polynomial 43, [12, 53, 49], ⟨235, true, (22391/62500)⟩⟩]
def state34 : List Endpoint := [⟨235, true, (22391/62500)⟩, ⟨16, true, (343071/1000000)⟩, ⟨59, true, (83451/250000)⟩, ⟨15, true, (48687/125000)⟩, ⟨14, true, (436289/1000000)⟩, ⟨135, true, (29977/40000)⟩, ⟨134, true, (704729/1000000)⟩, ⟨124, true, (704729/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 45, [50, 48, 20], ⟨359, true, (13789/40000)⟩⟩, ⟨.polynomial 46, [18, 13, 41], ⟨478, true, (326237/1000000)⟩⟩, ⟨.polynomial 47, [64, 7, 25, 2, 39], ⟨123, true, (59433/250000)⟩⟩, ⟨.polynomial 49, [3, 27, 0, 53, 35], ⟨236, true, (173067/1000000)⟩⟩, ⟨.polynomial 7, [56, 28, 10, 54, 36], ⟨346, true, (126711/1000000)⟩⟩, ⟨.polynomial 64, [31, 52, 9, 61, 40], ⟨45, true, (201999/1000000)⟩⟩, ⟨.polynomial 50, [29, 48, 7, 55, 25], ⟨17, true, (125991/1000000)⟩⟩, ⟨.polynomial 51, [4, 17, 14, 56, 40], ⟨127, true, (58341/500000)⟩⟩]
def state35 : List Endpoint := [⟨127, true, (58341/500000)⟩, ⟨17, true, (125991/1000000)⟩, ⟨45, true, (201999/1000000)⟩, ⟨346, true, (126711/1000000)⟩, ⟨236, true, (173067/1000000)⟩, ⟨123, true, (59433/250000)⟩, ⟨478, true, (326237/1000000)⟩, ⟨359, true, (13789/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 10, [14, 50, 57, 35, 27], ⟨147, true, (152211/1000000)⟩⟩, ⟨.polynomial 52, [14, 51, 58, 24, 28], ⟨157, true, (171067/1000000)⟩⟩, ⟨.polynomial 13, [34, 69, 52, 71, 59, 40, 46], ⟨367, true, (175399/1000000)⟩⟩, ⟨.polynomial 53, [37, 35, 66, 34, 71, 8, 44], ⟨26, true, (241873/1000000)⟩⟩, ⟨.polynomial 54, [65, 35, 70, 9, 37, 61, 43], ⟨27, true, (34369/250000)⟩⟩, ⟨.polynomial 55, [7, 37, 59, 36, 73, 18, 46], ⟨56, true, (40941/200000)⟩⟩, ⟨.polynomial 56, [8, 63, 36, 37, 73, 20, 46], ⟨47, true, (160073/1000000)⟩⟩, ⟨.polynomial 57, [1, 64, 36, 38, 74, 39, 47], ⟨67, true, (126113/1000000)⟩⟩]
def state36 : List Endpoint := [⟨67, true, (126113/1000000)⟩, ⟨47, true, (160073/1000000)⟩, ⟨56, true, (40941/200000)⟩, ⟨27, true, (34369/250000)⟩, ⟨26, true, (241873/1000000)⟩, ⟨367, true, (175399/1000000)⟩, ⟨157, true, (171067/1000000)⟩, ⟨147, true, (152211/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 58, [21, 76, 19, 11, 39, 62, 53], ⟨146, true, (177157/1000000)⟩⟩, ⟨.polynomial 23, [5, 77, 72], ⟨24, true, (427873/1000000)⟩⟩, ⟨.polynomial 59, [5, 76, 71], ⟨29, true, (80869/250000)⟩⟩, ⟨.polynomial 26, [78, 12, 9], ⟨15, true, (195029/500000)⟩⟩, ⟨.polynomial 60, [13, 4, 62], ⟨16, true, (21569/62500)⟩⟩, ⟨.polynomial 27, [17, 75, 71], ⟨235, true, (359067/1000000)⟩⟩, ⟨.polynomial 61, [14, 40, 64], ⟨126, true, (381333/1000000)⟩⟩, ⟨.polynomial 62, [56, 72, 14], ⟨347, false, (313249/500000)⟩⟩]
def state37 : List Endpoint := [⟨347, false, (313249/500000)⟩, ⟨126, true, (381333/1000000)⟩, ⟨235, true, (359067/1000000)⟩, ⟨16, true, (21569/62500)⟩, ⟨15, true, (195029/500000)⟩, ⟨29, true, (80869/250000)⟩, ⟨24, true, (427873/1000000)⟩, ⟨146, true, (177157/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 63, [56, 73, 14], ⟨357, false, (305221/500000)⟩⟩, ⟨.polynomial 31, [74, 14, 67], ⟨136, true, (361399/1000000)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (195029/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [66, 80, 85, 14, 21, 83, 71], ⟨457, true, (36209/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 23, 88, 42, 87, 44, 0], ⟨567, true, (15007/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [67, 24, 89, 43, 31, 28, 73], ⟨569, true, (31787/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [67, 80, 16, 44, 3, 62], ⟨136, false, (133831/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 21, 24, 90, 19, 85, 8], ⟨267, true, (43419/250000)⟩⟩]
def state38 : List Endpoint := [⟨267, true, (43419/250000)⟩, ⟨136, false, (133831/250000)⟩, ⟨569, true, (31787/200000)⟩, ⟨567, true, (15007/100000)⟩, ⟨457, true, (36209/250000)⟩, ⟨13, true, (195029/500000)⟩, ⟨136, true, (361399/1000000)⟩, ⟨357, false, (305221/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨267, true, (43419/250000)⟩, ⟨136, false, (133831/250000)⟩, ⟨569, true, (31787/200000)⟩, ⟨567, true, (15007/100000)⟩, ⟨457, true, (36209/250000)⟩, ⟨13, true, (195029/500000)⟩, ⟨136, true, (361399/1000000)⟩, ⟨357, false, (305221/500000)⟩, ⟨347, false, (313249/500000)⟩, ⟨235, true, (359067/1000000)⟩, ⟨16, true, (21569/62500)⟩, ⟨29, true, (80869/250000)⟩, ⟨24, true, (427873/1000000)⟩, ⟨146, true, (177157/1000000)⟩, ⟨67, true, (126113/1000000)⟩, ⟨47, true, (160073/1000000)⟩, ⟨56, true, (40941/200000)⟩, ⟨367, true, (175399/1000000)⟩, ⟨157, true, (171067/1000000)⟩, ⟨127, true, (58341/500000)⟩, ⟨17, true, (125991/1000000)⟩, ⟨346, true, (126711/1000000)⟩, ⟨123, true, (59433/250000)⟩, ⟨478, true, (326237/1000000)⟩, ⟨359, true, (13789/40000)⟩, ⟨135, true, (29977/40000)⟩, ⟨134, true, (704729/1000000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 27, 29, 30, 31, 37, 38, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [32, 18, 20, 55, 56, 42, 13], ⟨467, true, (105077/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [31, 38, 50, 20, 10, 26, 25], ⟨357, true, (421267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [10, 1, 19, 23, 27, 45, 20], ⟨156, true, (241119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [31, 0, 9, 49, 60, 8], ⟨36, true, (19613/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [32, 1, 10, 50, 13, 26], ⟨236, true, (173669/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 8, 22, 51, 52, 46, 28], ⟨468, true, (128533/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 44, 23, 51, 11, 16], ⟨17, true, (127717/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 45, 24, 52, 33, 20], ⟨147, true, (153207/1000000)⟩⟩]
def state39 : List Endpoint := [⟨147, true, (153207/1000000)⟩, ⟨17, true, (127717/1000000)⟩, ⟨468, true, (128533/1000000)⟩, ⟨236, true, (173669/1000000)⟩, ⟨36, true, (19613/62500)⟩, ⟨156, true, (241119/1000000)⟩, ⟨357, true, (421267/1000000)⟩, ⟨467, true, (105077/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 46, 25, 53, 33, 5], ⟨157, true, (172083/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 47, 26, 54, 33, 48, 11], ⟨579, true, (29637/200000)⟩⟩, ⟨.polynomial 35, [9, 48], ⟨124, true, (704927/1000000)⟩⟩, ⟨.polynomial 36, [10, 49], ⟨134, true, (704927/1000000)⟩⟩, ⟨.polynomial 37, [15, 50], ⟨135, true, (4687/6250)⟩⟩, ⟨.polynomial 39, [28, 6, 5], ⟨14, true, (440997/1000000)⟩⟩, ⟨.polynomial 40, [69, 7, 5], ⟨15, true, (491/1250)⟩⟩, ⟨.polynomial 41, [70, 69, 5], ⟨59, true, (66837/200000)⟩⟩]
def state40 : List Endpoint := [⟨59, true, (66837/200000)⟩, ⟨15, true, (491/1250)⟩, ⟨14, true, (440997/1000000)⟩, ⟨135, true, (4687/6250)⟩, ⟨134, true, (704927/1000000)⟩, ⟨124, true, (704927/1000000)⟩, ⟨579, true, (29637/200000)⟩, ⟨157, true, (172083/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 42, [9, 30, 54], ⟨16, true, (34683/100000)⟩⟩, ⟨.polynomial 43, [12, 67, 63], ⟨235, true, (359669/1000000)⟩⟩, ⟨.polynomial 45, [64, 62, 20], ⟨359, true, (68987/200000)⟩⟩, ⟨.polynomial 46, [18, 13, 55], ⟨478, true, (32661/100000)⟩⟩, ⟨.polynomial 47, [78, 7, 25, 2, 53], ⟨123, true, (120087/500000)⟩⟩, ⟨.polynomial 49, [3, 27, 0, 67, 49], ⟨236, true, (174177/1000000)⟩⟩, ⟨.polynomial 7, [70, 28, 10, 68, 50], ⟨346, true, (63413/500000)⟩⟩, ⟨.polynomial 64, [35, 66, 9, 75, 54], ⟨45, true, (51029/250000)⟩⟩]
def state41 : List Endpoint := [⟨45, true, (51029/250000)⟩, ⟨346, true, (63413/500000)⟩, ⟨236, true, (174177/1000000)⟩, ⟨123, true, (120087/500000)⟩, ⟨478, true, (32661/100000)⟩, ⟨359, true, (68987/200000)⟩, ⟨235, true, (359669/1000000)⟩, ⟨16, true, (34683/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 50, [29, 62, 7, 69, 25], ⟨17, true, (128017/1000000)⟩⟩, ⟨.polynomial 51, [4, 17, 14, 70, 54], ⟨127, true, (58709/500000)⟩⟩, ⟨.polynomial 10, [14, 64, 71, 39, 27], ⟨147, true, (153241/1000000)⟩⟩, ⟨.polynomial 52, [14, 65, 72, 24, 28], ⟨157, true, (172169/1000000)⟩⟩, ⟨.polynomial 13, [34, 83, 66, 85, 73, 44, 60], ⟨367, true, (175809/1000000)⟩⟩, ⟨.polynomial 53, [41, 35, 80, 34, 85, 8, 58], ⟨26, true, (61157/250000)⟩⟩, ⟨.polynomial 54, [79, 35, 84, 9, 41, 75, 57], ⟨27, true, (138691/1000000)⟩⟩, ⟨.polynomial 55, [7, 37, 73, 36, 87, 18, 60], ⟨56, true, (51561/250000)⟩⟩]
def state42 : List Endpoint := [⟨56, true, (51561/250000)⟩, ⟨27, true, (138691/1000000)⟩, ⟨26, true, (61157/250000)⟩, ⟨367, true, (175809/1000000)⟩, ⟨157, true, (172169/1000000)⟩, ⟨147, true, (153241/1000000)⟩, ⟨127, true, (58709/500000)⟩, ⟨17, true, (128017/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨56, true, (51561/250000)⟩, ⟨27, true, (138691/1000000)⟩, ⟨26, true, (61157/250000)⟩, ⟨367, true, (175809/1000000)⟩, ⟨157, true, (172169/1000000)⟩, ⟨147, true, (153241/1000000)⟩, ⟨127, true, (58709/500000)⟩, ⟨17, true, (128017/1000000)⟩, ⟨45, true, (51029/250000)⟩, ⟨346, true, (63413/500000)⟩, ⟨236, true, (174177/1000000)⟩, ⟨123, true, (120087/500000)⟩, ⟨478, true, (32661/100000)⟩, ⟨359, true, (68987/200000)⟩, ⟨59, true, (66837/200000)⟩, ⟨15, true, (491/1250)⟩, ⟨135, true, (4687/6250)⟩, ⟨134, true, (704927/1000000)⟩, ⟨36, true, (19613/62500)⟩, ⟨357, true, (421267/1000000)⟩, ⟨267, true, (43419/250000)⟩, ⟨567, true, (15007/100000)⟩, ⟨457, true, (36209/250000)⟩, ⟨13, true, (195029/500000)⟩, ⟨136, true, (361399/1000000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 28, 30, 32, 35, 36, 37, 38, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 56, [8, 43, 22, 23, 53, 17, 26], ⟨47, true, (161273/1000000)⟩⟩, ⟨.polynomial 57, [1, 44, 22, 24, 54, 25, 27], ⟨67, true, (63651/500000)⟩⟩, ⟨.polynomial 58, [18, 56, 17, 11, 25, 42, 33], ⟨146, true, (178197/1000000)⟩⟩, ⟨.polynomial 23, [5, 57, 52], ⟨24, true, (107657/250000)⟩⟩, ⟨.polynomial 59, [5, 56, 51], ⟨29, true, (324691/1000000)⟩⟩, ⟨.polynomial 26, [58, 12, 9], ⟨15, true, (196593/500000)⟩⟩, ⟨.polynomial 60, [13, 4, 42], ⟨16, true, (348319/1000000)⟩⟩, ⟨.polynomial 27, [17, 55, 51], ⟨235, true, (360177/1000000)⟩⟩]
def state43 : List Endpoint := [⟨235, true, (360177/1000000)⟩, ⟨16, true, (348319/1000000)⟩, ⟨15, true, (196593/500000)⟩, ⟨29, true, (324691/1000000)⟩, ⟨24, true, (107657/250000)⟩, ⟨146, true, (178197/1000000)⟩, ⟨67, true, (63651/500000)⟩, ⟨47, true, (161273/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 61, [14, 28, 44], ⟨126, true, (192047/500000)⟩⟩, ⟨.polynomial 62, [36, 52, 14], ⟨347, false, (156367/250000)⟩⟩, ⟨.polynomial 63, [36, 53, 14], ⟨357, false, (30467/50000)⟩⟩, ⟨.polynomial 31, [54, 14, 47], ⟨136, true, (361809/1000000)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (196593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [46, 60, 65, 14, 21, 63, 51], ⟨457, true, (18151/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [46, 23, 68, 32, 67, 33, 0], ⟨567, true, (75181/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [47, 24, 69, 33, 29, 28, 53], ⟨569, true, (39763/250000)⟩⟩]
def state44 : List Endpoint := [⟨569, true, (39763/250000)⟩, ⟨567, true, (75181/500000)⟩, ⟨457, true, (18151/125000)⟩, ⟨13, true, (196593/500000)⟩, ⟨136, true, (361809/1000000)⟩, ⟨357, false, (30467/50000)⟩, ⟨347, false, (156367/250000)⟩, ⟨126, true, (192047/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [47, 60, 16, 34, 3, 42], ⟨136, false, (133363/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 21, 24, 70, 19, 65, 8], ⟨267, true, (87529/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 22, 25, 71, 72, 58, 15], ⟨467, true, (52613/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [47, 54, 66, 25, 11, 35, 32], ⟨357, true, (421693/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [10, 1, 23, 29, 36, 61, 24], ⟨156, true, (30221/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [47, 0, 9, 65, 76, 8], ⟨36, true, (314449/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [48, 1, 10, 66, 14, 33], ⟨236, true, (43639/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 8, 26, 67, 68, 62, 35], ⟨468, true, (64327/500000)⟩⟩]
def state45 : List Endpoint := [⟨468, true, (64327/500000)⟩, ⟨236, true, (43639/250000)⟩, ⟨36, true, (314449/1000000)⟩, ⟨156, true, (30221/125000)⟩, ⟨357, true, (421693/1000000)⟩, ⟨467, true, (52613/500000)⟩, ⟨267, true, (87529/500000)⟩, ⟨136, false, (133363/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 60, 27, 67, 11, 17], ⟨17, true, (129271/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 61, 28, 68, 42, 22], ⟨147, true, (3849/25000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 62, 29, 69, 42, 5], ⟨157, true, (172887/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 63, 30, 70, 40, 64, 11], ⟨579, true, (37109/250000)⟩⟩, ⟨.polynomial 35, [9, 64], ⟨124, true, (176269/250000)⟩⟩, ⟨.polynomial 36, [10, 65], ⟨134, true, (176269/250000)⟩⟩, ⟨.polynomial 37, [15, 66], ⟨135, true, (187553/250000)⟩⟩, ⟨.polynomial 39, [30, 6, 5], ⟨14, true, (55563/125000)⟩⟩]
def state46 : List Endpoint := [⟨14, true, (55563/125000)⟩, ⟨135, true, (187553/250000)⟩, ⟨134, true, (176269/250000)⟩, ⟨124, true, (176269/250000)⟩, ⟨579, true, (37109/250000)⟩, ⟨157, true, (172887/1000000)⟩, ⟨147, true, (3849/25000)⟩, ⟨17, true, (129271/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [85, 7, 5], ⟨15, true, (197579/500000)⟩⟩, ⟨.polynomial 41, [86, 85, 5], ⟨59, true, (83609/250000)⟩⟩, ⟨.polynomial 42, [9, 32, 70], ⟨16, true, (349573/1000000)⟩⟩, ⟨.polynomial 43, [12, 83, 79], ⟨235, true, (90139/250000)⟩⟩, ⟨.polynomial 45, [80, 78, 20], ⟨359, true, (86263/250000)⟩⟩, ⟨.polynomial 46, [18, 13, 71], ⟨478, true, (2043/6250)⟩⟩, ⟨.polynomial 47, [94, 7, 25, 2, 69], ⟨123, true, (24189/100000)⟩⟩, ⟨.polynomial 49, [3, 27, 0, 83, 65], ⟨236, true, (10931/62500)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (10931/62500)⟩, ⟨123, true, (24189/100000)⟩, ⟨478, true, (2043/6250)⟩, ⟨359, true, (86263/250000)⟩, ⟨235, true, (90139/250000)⟩, ⟨16, true, (349573/1000000)⟩, ⟨59, true, (83609/250000)⟩, ⟨15, true, (197579/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨236, true, (10931/62500)⟩, ⟨123, true, (24189/100000)⟩, ⟨478, true, (2043/6250)⟩, ⟨359, true, (86263/250000)⟩, ⟨16, true, (349573/1000000)⟩, ⟨59, true, (83609/250000)⟩, ⟨15, true, (197579/500000)⟩, ⟨14, true, (55563/125000)⟩, ⟨135, true, (187553/250000)⟩, ⟨134, true, (176269/250000)⟩, ⟨124, true, (176269/250000)⟩, ⟨147, true, (3849/25000)⟩, ⟨36, true, (314449/1000000)⟩, ⟨156, true, (30221/125000)⟩, ⟨357, true, (421693/1000000)⟩, ⟨267, true, (87529/500000)⟩, ⟨136, false, (133363/250000)⟩, ⟨567, true, (75181/500000)⟩, ⟨457, true, (18151/125000)⟩, ⟨13, true, (196593/500000)⟩, ⟨136, true, (361809/1000000)⟩, ⟨29, true, (324691/1000000)⟩, ⟨24, true, (107657/250000)⟩, ⟨146, true, (178197/1000000)⟩, ⟨56, true, (51561/250000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨129, false, (31821357679/62500000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 18, 19, 20, 22, 23, 25, 26, 27, 28, 35, 36, 37, 40, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 7, [46, 20, 9, 44, 26], ⟨346, true, (1269/10000)⟩⟩, ⟨.polynomial 64, [23, 42, 8, 51, 30], ⟨45, true, (51411/250000)⟩⟩, ⟨.polynomial 50, [21, 38, 6, 45, 18], ⟨17, true, (129489/1000000)⟩⟩, ⟨.polynomial 51, [4, 14, 13, 46, 30], ⟨127, true, (14743/125000)⟩⟩, ⟨.polynomial 10, [13, 40, 47, 27, 20], ⟨147, true, (76993/500000)⟩⟩, ⟨.polynomial 52, [13, 41, 48, 18, 21], ⟨157, true, (86469/500000)⟩⟩, ⟨.polynomial 13, [26, 59, 42, 61, 49, 30, 36], ⟨367, true, (176089/1000000)⟩⟩, ⟨.polynomial 53, [29, 27, 56, 26, 61, 8, 34], ⟨26, true, (246489/1000000)⟩⟩]
def state48 : List Endpoint := [⟨26, true, (246489/1000000)⟩, ⟨367, true, (176089/1000000)⟩, ⟨157, true, (86469/500000)⟩, ⟨147, true, (76993/500000)⟩, ⟨127, true, (14743/125000)⟩, ⟨17, true, (129489/1000000)⟩, ⟨45, true, (51411/250000)⟩, ⟨346, true, (1269/10000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 54, [55, 27, 60, 9, 29, 51, 33], ⟨27, true, (34893/250000)⟩⟩, ⟨.polynomial 55, [7, 29, 49, 28, 63, 17, 36], ⟨56, true, (207339/1000000)⟩⟩, ⟨.polynomial 56, [8, 53, 28, 29, 63, 19, 36], ⟨47, true, (162137/1000000)⟩⟩, ⟨.polynomial 57, [1, 54, 28, 30, 64, 31, 37], ⟨67, true, (12813/100000)⟩⟩, ⟨.polynomial 58, [20, 66, 18, 11, 31, 52, 43], ⟨146, true, (22367/125000)⟩⟩, ⟨.polynomial 23, [5, 67, 62], ⟨24, true, (432489/1000000)⟩⟩, ⟨.polynomial 59, [5, 66, 61], ⟨29, true, (81393/250000)⟩⟩, ⟨.polynomial 26, [68, 12, 9], ⟨15, true, (395427/1000000)⟩⟩]
def state49 : List Endpoint := [⟨15, true, (395427/1000000)⟩, ⟨29, true, (81393/250000)⟩, ⟨24, true, (432489/1000000)⟩, ⟨146, true, (22367/125000)⟩, ⟨67, true, (12813/100000)⟩, ⟨47, true, (162137/1000000)⟩, ⟨56, true, (207339/1000000)⟩, ⟨27, true, (34893/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 60, [13, 4, 52], ⟨16, true, (350619/1000000)⟩⟩, ⟨.polynomial 27, [17, 65, 61], ⟨235, true, (5639/15625)⟩⟩, ⟨.polynomial 61, [14, 33, 54], ⟨126, true, (193001/500000)⟩⟩, ⟨.polynomial 62, [46, 62, 14], ⟨347, false, (624723/1000000)⟩⟩, ⟨.polynomial 63, [46, 63, 14], ⟨357, false, (608571/1000000)⟩⟩, ⟨.polynomial 31, [64, 14, 57], ⟨136, true, (362089/1000000)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (395427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [56, 70, 75, 14, 21, 73, 61], ⟨457, true, (36369/250000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (36369/250000)⟩, ⟨13, true, (395427/1000000)⟩, ⟨136, true, (362089/1000000)⟩, ⟨357, false, (608571/1000000)⟩, ⟨347, false, (624723/1000000)⟩, ⟨126, true, (193001/500000)⟩, ⟨235, true, (5639/15625)⟩, ⟨16, true, (350619/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 23, 78, 36, 77, 38, 0], ⟨567, true, (30111/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [57, 24, 79, 37, 30, 28, 63], ⟨569, true, (79563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [57, 70, 16, 38, 3, 52], ⟨136, false, (532119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 21, 24, 80, 19, 75, 8], ⟨267, true, (22001/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 22, 25, 81, 82, 68, 15], ⟨467, true, (26333/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [57, 64, 76, 25, 11, 37, 32], ⟨357, true, (6593/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [10, 1, 23, 29, 38, 71, 24], ⟨156, true, (242219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [57, 0, 9, 75, 86, 8], ⟨36, true, (157449/500000)⟩⟩]
def state51 : List Endpoint := [⟨36, true, (157449/500000)⟩, ⟨156, true, (242219/1000000)⟩, ⟨357, true, (6593/15625)⟩, ⟨467, true, (26333/250000)⟩, ⟨267, true, (22001/125000)⟩, ⟨136, false, (532119/1000000)⟩, ⟨569, true, (79563/500000)⟩, ⟨567, true, (30111/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨36, true, (157449/500000)⟩, ⟨156, true, (242219/1000000)⟩, ⟨357, true, (6593/15625)⟩, ⟨467, true, (26333/250000)⟩, ⟨267, true, (22001/125000)⟩, ⟨136, false, (532119/1000000)⟩, ⟨569, true, (79563/500000)⟩, ⟨567, true, (30111/200000)⟩, ⟨457, true, (36369/250000)⟩, ⟨13, true, (395427/1000000)⟩, ⟨136, true, (362089/1000000)⟩, ⟨357, false, (608571/1000000)⟩, ⟨235, true, (5639/15625)⟩, ⟨16, true, (350619/1000000)⟩, ⟨29, true, (81393/250000)⟩, ⟨24, true, (432489/1000000)⟩, ⟨146, true, (22367/125000)⟩, ⟨67, true, (12813/100000)⟩, ⟨47, true, (162137/1000000)⟩, ⟨56, true, (207339/1000000)⟩, ⟨367, true, (176089/1000000)⟩, ⟨123, true, (24189/100000)⟩, ⟨478, true, (2043/6250)⟩, ⟨359, true, (86263/250000)⟩, ⟨135, true, (187553/250000)⟩, ⟨134, true, (176269/250000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (125491/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22, 25, 33, 34, 35, 40, 41, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [27, 1, 10, 44, 12, 21], ⟨236, true, (10947/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [12, 8, 21, 45, 46, 40, 23], ⟨468, true, (6437/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 38, 22, 45, 11, 15], ⟨17, true, (32597/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 39, 23, 46, 28, 19], ⟨147, true, (154501/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [9, 40, 24, 47, 28, 5], ⟨157, true, (3469/20000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 41, 25, 48, 28, 42, 11], ⟨579, true, (2322/15625)⟩⟩, ⟨.polynomial 35, [9, 42], ⟨124, true, (352591/500000)⟩⟩, ⟨.polynomial 36, [10, 43], ⟨134, true, (352591/500000)⟩⟩]
def state52 : List Endpoint := [⟨134, true, (352591/500000)⟩, ⟨124, true, (352591/500000)⟩, ⟨579, true, (2322/15625)⟩, ⟨157, true, (3469/20000)⟩, ⟨147, true, (154501/1000000)⟩, ⟨17, true, (32597/250000)⟩, ⟨468, true, (6437/50000)⟩, ⟨236, true, (10947/62500)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 37, [15, 44], ⟨135, true, (150081/200000)⟩⟩, ⟨.polynomial 39, [27, 6, 5], ⟨14, true, (223513/500000)⟩⟩, ⟨.polynomial 40, [63, 7, 5], ⟨15, true, (198419/500000)⟩⟩, ⟨.polynomial 41, [64, 63, 5], ⟨59, true, (20913/62500)⟩⟩, ⟨.polynomial 42, [9, 29, 48], ⟨16, true, (175759/500000)⟩⟩, ⟨.polynomial 43, [12, 61, 57], ⟨235, true, (5643/15625)⟩⟩, ⟨.polynomial 45, [58, 56, 20], ⟨359, true, (172563/500000)⟩⟩, ⟨.polynomial 46, [18, 13, 49], ⟨478, true, (10221/31250)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (10221/31250)⟩, ⟨359, true, (172563/500000)⟩, ⟨235, true, (5643/15625)⟩, ⟨16, true, (175759/500000)⟩, ⟨59, true, (20913/62500)⟩, ⟨15, true, (198419/500000)⟩, ⟨14, true, (223513/500000)⟩, ⟨135, true, (150081/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 47, [72, 7, 25, 2, 47], ⟨123, true, (7597/31250)⟩⟩, ⟨.polynomial 49, [3, 27, 0, 61, 44], ⟨236, true, (175387/1000000)⟩⟩, ⟨.polynomial 7, [64, 28, 10, 62, 45], ⟨346, true, (15869/125000)⟩⟩, ⟨.polynomial 64, [34, 60, 9, 69, 48], ⟨45, true, (8269/40000)⟩⟩, ⟨.polynomial 50, [29, 56, 7, 63, 25], ⟨17, true, (26109/200000)⟩⟩, ⟨.polynomial 51, [4, 17, 14, 64, 49], ⟨127, true, (118321/1000000)⟩⟩, ⟨.polynomial 10, [14, 58, 65, 38, 27], ⟨147, true, (154519/1000000)⟩⟩, ⟨.polynomial 52, [14, 59, 66, 24, 28], ⟨157, true, (173483/1000000)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (173483/1000000)⟩, ⟨147, true, (154519/1000000)⟩, ⟨127, true, (118321/1000000)⟩, ⟨17, true, (26109/200000)⟩, ⟨45, true, (8269/40000)⟩, ⟨346, true, (15869/125000)⟩, ⟨236, true, (175387/1000000)⟩, ⟨123, true, (7597/31250)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 13, [34, 77, 60, 79, 67, 43, 54], ⟨367, true, (88143/500000)⟩⟩, ⟨.polynomial 53, [40, 35, 74, 34, 79, 8, 53], ⟨26, true, (247769/1000000)⟩⟩, ⟨.polynomial 54, [73, 35, 78, 9, 40, 69, 52], ⟨27, true, (140203/1000000)⟩⟩, ⟨.polynomial 55, [7, 37, 67, 36, 81, 18, 55], ⟨56, true, (104057/500000)⟩⟩, ⟨.polynomial 56, [8, 71, 36, 37, 81, 20, 55], ⟨47, true, (162757/1000000)⟩⟩, ⟨.polynomial 57, [1, 72, 36, 38, 82, 39, 56], ⟨67, true, (64357/500000)⟩⟩, ⟨.polynomial 58, [21, 84, 19, 11, 39, 70, 61], ⟨146, true, (89731/500000)⟩⟩, ⟨.polynomial 23, [5, 85, 80], ⟨24, true, (433769/1000000)⟩⟩]
def state55 : List Endpoint := [⟨24, true, (433769/1000000)⟩, ⟨146, true, (89731/500000)⟩, ⟨67, true, (64357/500000)⟩, ⟨47, true, (162757/1000000)⟩, ⟨56, true, (104057/500000)⟩, ⟨27, true, (140203/1000000)⟩, ⟨26, true, (247769/1000000)⟩, ⟨367, true, (88143/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨24, true, (433769/1000000)⟩, ⟨146, true, (89731/500000)⟩, ⟨67, true, (64357/500000)⟩, ⟨47, true, (162757/1000000)⟩, ⟨56, true, (104057/500000)⟩, ⟨27, true, (140203/1000000)⟩, ⟨26, true, (247769/1000000)⟩, ⟨367, true, (88143/500000)⟩, ⟨157, true, (173483/1000000)⟩, ⟨147, true, (154519/1000000)⟩, ⟨127, true, (118321/1000000)⟩, ⟨17, true, (26109/200000)⟩, ⟨45, true, (8269/40000)⟩, ⟨346, true, (15869/125000)⟩, ⟨236, true, (175387/1000000)⟩, ⟨123, true, (7597/31250)⟩, ⟨478, true, (10221/31250)⟩, ⟨359, true, (172563/500000)⟩, ⟨59, true, (20913/62500)⟩, ⟨135, true, (150081/200000)⟩, ⟨134, true, (352591/500000)⟩, ⟨36, true, (157449/500000)⟩, ⟨357, true, (6593/15625)⟩, ⟨267, true, (22001/125000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨34, false, (204453155839/250000000000)⟩, ⟨29, false, (529262692483/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 32, 34, 36, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 59, [5, 47, 43], ⟨29, true, (326203/1000000)⟩⟩, ⟨.polynomial 26, [49, 12, 9], ⟨15, true, (99257/250000)⟩⟩, ⟨.polynomial 60, [13, 4, 36], ⟨16, true, (352259/1000000)⟩⟩, ⟨.polynomial 27, [17, 47, 44], ⟨235, true, (361387/1000000)⟩⟩, ⟨.polynomial 61, [14, 27, 38], ⟨126, true, (387329/1000000)⟩⟩, ⟨.polynomial 62, [31, 45, 14], ⟨347, false, (62419/100000)⟩⟩, ⟨.polynomial 63, [31, 46, 14], ⟨357, false, (304013/500000)⟩⟩, ⟨.polynomial 31, [47, 14, 41], ⟨136, true, (181143/500000)⟩⟩]
def state56 : List Endpoint := [⟨136, true, (181143/500000)⟩, ⟨357, false, (304013/500000)⟩, ⟨347, false, (62419/100000)⟩, ⟨126, true, (387329/1000000)⟩, ⟨235, true, (361387/1000000)⟩, ⟨16, true, (352259/1000000)⟩, ⟨15, true, (99257/250000)⟩, ⟨29, true, (326203/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 34, [6], ⟨13, true, (99257/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [40, 52, 56, 14, 21, 54, 45], ⟨457, true, (72833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [40, 23, 59, 31, 58, 32, 0], ⟨567, true, (75343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [41, 24, 60, 32, 29, 28, 47], ⟨569, true, (19897/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [41, 53, 16, 33, 3, 37], ⟨136, false, (531173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 21, 24, 61, 19, 57, 8], ⟨267, true, (17667/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 22, 25, 62, 63, 52, 15], ⟨467, true, (1647/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [9, 0, 22, 28, 34, 54, 23], ⟨156, true, (242539/1000000)⟩⟩]
def state57 : List Endpoint := [⟨156, true, (242539/1000000)⟩, ⟨467, true, (1647/15625)⟩, ⟨267, true, (17667/100000)⟩, ⟨136, false, (531173/1000000)⟩, ⟨569, true, (19897/125000)⟩, ⟨567, true, (75343/500000)⟩, ⟨457, true, (72833/500000)⟩, ⟨13, true, (99257/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [41, 0, 8, 57, 66, 7], ⟨36, true, (315217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [42, 1, 9, 58, 13, 32], ⟨236, true, (87783/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,8, true⟩, [11, 7, 25, 59, 60, 55, 34], ⟨468, true, (64401/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 53, 26, 59, 10, 16], ⟨17, true, (32797/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [7, 54, 27, 60, 40, 21], ⟨147, true, (154887/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [8, 55, 28, 61, 38, 56, 9], ⟨579, true, (148729/1000000)⟩⟩, ⟨.polynomial 35, [7, 56], ⟨124, true, (352629/500000)⟩⟩, ⟨.polynomial 36, [8, 57], ⟨134, true, (352629/500000)⟩⟩]
def state58 : List Endpoint := [⟨134, true, (352629/500000)⟩, ⟨124, true, (352629/500000)⟩, ⟨579, true, (148729/1000000)⟩, ⟨147, true, (154887/1000000)⟩, ⟨17, true, (32797/250000)⟩, ⟨468, true, (64401/500000)⟩, ⟨236, true, (87783/500000)⟩, ⟨36, true, (315217/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨134, true, (352629/500000)⟩, ⟨124, true, (352629/500000)⟩, ⟨579, true, (148729/1000000)⟩, ⟨147, true, (154887/1000000)⟩, ⟨17, true, (32797/250000)⟩, ⟨468, true, (64401/500000)⟩, ⟨236, true, (87783/500000)⟩, ⟨36, true, (315217/1000000)⟩, ⟨156, true, (242539/1000000)⟩, ⟨467, true, (1647/15625)⟩, ⟨267, true, (17667/100000)⟩, ⟨136, false, (531173/1000000)⟩, ⟨567, true, (75343/500000)⟩, ⟨13, true, (99257/250000)⟩, ⟨136, true, (181143/500000)⟩, ⟨29, true, (326203/1000000)⟩, ⟨24, true, (433769/1000000)⟩, ⟨67, true, (64357/500000)⟩, ⟨47, true, (162757/1000000)⟩, ⟨56, true, (104057/500000)⟩, ⟨139, false, (499619169/781250000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨134, false, (871709/1000000)⟩, ⟨124, false, (871709/1000000)⟩, ⟨15, false, (324022200171/500000000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (128291/1000000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (329487/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 23, 24, 26, 27, 28, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 37, [12, 28], ⟨135, true, (93817/125000)⟩⟩, ⟨.polynomial 39, [19, 5, 4], ⟨14, true, (7013/15625)⟩⟩, ⟨.polynomial 41, [42, 41, 4], ⟨59, true, (334729/1000000)⟩⟩, ⟨.polynomial 42, [7, 20, 31], ⟨16, true, (176451/500000)⟩⟩, ⟨.polynomial 43, [10, 40, 37], ⟨235, true, (180783/500000)⟩⟩, ⟨.polynomial 46, [14, 10, 31], ⟨478, true, (32721/100000)⟩⟩, ⟨.polynomial 47, [49, 5, 19, 1, 31], ⟨123, true, (243967/1000000)⟩⟩, ⟨.polynomial 49, [2, 21, 0, 40, 28], ⟨236, true, (43933/250000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (43933/250000)⟩, ⟨123, true, (243967/1000000)⟩, ⟨478, true, (32721/100000)⟩, ⟨235, true, (180783/500000)⟩, ⟨16, true, (176451/500000)⟩, ⟨59, true, (334729/1000000)⟩, ⟨14, true, (7013/15625)⟩, ⟨135, true, (93817/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 64, [24, 39, 6, 45, 31], ⟨45, true, (51873/250000)⟩⟩, ⟨.polynomial 50, [22, 37, 5, 41, 20], ⟨17, true, (1313/10000)⟩⟩, ⟨.polynomial 51, [3, 13, 11, 42, 32], ⟨127, true, (11859/100000)⟩⟩, ⟨.polynomial 52, [10, 39, 43, 19, 22], ⟨157, true, (173871/1000000)⟩⟩, ⟨.polynomial 13, [26, 52, 40, 54, 44, 31, 36], ⟨367, true, (7057/40000)⟩⟩, ⟨.polynomial 54, [48, 26, 52, 6, 28, 45, 33], ⟨27, true, (140653/1000000)⟩⟩, ⟨.polynomial 55, [5, 28, 44, 27, 55, 13, 36], ⟨56, true, (26083/125000)⟩⟩, ⟨.polynomial 57, [0, 47, 27, 28, 55, 29, 36], ⟨67, true, (129129/1000000)⟩⟩]
def state60 : List Endpoint := [⟨67, true, (129129/1000000)⟩, ⟨56, true, (26083/125000)⟩, ⟨27, true, (140653/1000000)⟩, ⟨367, true, (7057/40000)⟩, ⟨157, true, (173871/1000000)⟩, ⟨127, true, (11859/100000)⟩, ⟨17, true, (1313/10000)⟩, ⟨45, true, (51873/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 59, [2, 55, 51], ⟨29, true, (326653/1000000)⟩⟩, ⟨.polynomial 26, [57, 7, 5], ⟨15, true, (398171/1000000)⟩⟩, ⟨.polynomial 60, [8, 2, 46], ⟨16, true, (353429/1000000)⟩⟩, ⟨.polynomial 27, [11, 55, 52], ⟨235, true, (90433/250000)⟩⟩, ⟨.polynomial 61, [9, 30, 48], ⟨126, true, (19413/50000)⟩⟩, ⟨.polynomial 65, [10, 56, 48], ⟨129, true, (30459/100000)⟩⟩, ⟨.polynomial 31, [54, 9, 50], ⟨136, true, (14497/40000)⟩⟩, ⟨.polynomial 34, [5], ⟨13, true, (398171/1000000)⟩⟩]
def state61 : List Endpoint := [⟨13, true, (398171/1000000)⟩, ⟨136, true, (14497/40000)⟩, ⟨129, true, (30459/100000)⟩, ⟨126, true, (19413/50000)⟩, ⟨235, true, (90433/250000)⟩, ⟨16, true, (353429/1000000)⟩, ⟨15, true, (398171/1000000)⟩, ⟨29, true, (326653/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨13, true, (398171/1000000)⟩, ⟨136, true, (14497/40000)⟩, ⟨129, true, (30459/100000)⟩, ⟨126, true, (19413/50000)⟩, ⟨235, true, (90433/250000)⟩, ⟨16, true, (353429/1000000)⟩, ⟨29, true, (326653/1000000)⟩, ⟨56, true, (26083/125000)⟩, ⟨367, true, (7057/40000)⟩, ⟨478, true, (32721/100000)⟩, ⟨59, true, (334729/1000000)⟩, ⟨135, true, (93817/125000)⟩, ⟨134, true, (352629/500000)⟩, ⟨36, true, (315217/1000000)⟩, ⟨135, false, (874509/1000000)⟩, ⟨35, false, (874509/1000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 7, 9, 11, 18, 21, 23, 24, 31, 45, 49, 52, 53, 56, 57, 58, 59, 62, 64, 65, 67] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [12], ⟨145, false, (147371/500000)⟩⟩, ⟨.polynomial 67, [12], ⟨345, false, (31183/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,1, false⟩, [17, 21, 9, 15, 2, 16], ⟨136, false, (265251/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [0, 19, 11, 21, 3, 8], ⟨17, true, (131759/1000000)⟩⟩]
def state62 : List Endpoint := [⟨17, true, (131759/1000000)⟩, ⟨136, false, (265251/500000)⟩, ⟨345, false, (31183/125000)⟩, ⟨145, false, (147371/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-326653/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-398171/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-334729/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-90433/250000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-30459/100000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [((-93817/125000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor9 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-352629/500000),[])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-352629/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-353429/1000000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-14497/40000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-32721/100000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-131759/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-19413/50000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
  · have he := hb (⟨29, true, (326653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((326653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (398171/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((398171/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (334729/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((334729/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨235, true, (90433/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((90433/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (30459/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((30459/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨345, false, (31183/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((31183/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (352629/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((352629/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (147371/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((147371/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (353429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((353429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (14497/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((14497/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (32721/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((32721/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (131759/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((131759/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (19413/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((19413/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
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
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((142031/1000000),(204319/500000)), ((108331/500000),(127491/250000)), ((339527/500000),(871351/1000000)), ((629561/1000000),(864861/1000000)), ((339527/500000),(871351/1000000)), ((629561/1000000),(864861/1000000)), ((513767/1000000),(155723/200000)), ((404961/1000000),(134329/200000)), ((36391/200000),(202539/500000)), ((213417/500000),(10953/15625)), ((418991/500000),1), ((142031/1000000),(465951/1000000)), ((7327/40000),(96423/200000)), ((101653/125000),1)]

def box0 : Box := [((130707/1000000),(416401/1000000)), ((194569/1000000),(512777/1000000)), ((329487/500000),(436729/500000)), ((38523/62500),(871709/1000000)), ((329487/500000),(874509/1000000)), ((38523/62500),(871709/1000000)), ((457523/1000000),(390883/500000)), ((342741/1000000),(343203/500000)), ((80411/500000),(85049/200000)), ((396629/1000000),(715661/1000000)), ((813559/1000000),1), ((17097/125000),(121613/250000)), ((43753/250000),(489451/1000000)), ((98199/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(130707/1000000)⟩, ⟨1,1,true,(194569/1000000)⟩, ⟨2,0,false,(416401/1000000)⟩, ⟨3,12,false,(489451/1000000)⟩, ⟨4,11,true,(17097/125000)⟩, ⟨5,1,false,(512777/1000000)⟩, ⟨6,12,true,(43753/250000)⟩, ⟨7,2,false,(436729/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((130707/1000000),(207479/500000)), ((194569/1000000),(512777/1000000)), ((329487/500000),(436729/500000)), ((624759/1000000),(871709/1000000)), ((168507/250000),(874509/1000000)), ((38523/62500),(108381/125000)), ((23999/50000),(390883/500000)), ((342741/1000000),(343203/500000)), ((80411/500000),(85049/200000)), ((396629/1000000),(715661/1000000)), ((819169/1000000),1), ((17097/125000),(121613/250000)), ((43753/250000),(489451/1000000)), ((12492/15625),1)]
def cutGroup1 : List Cut := [⟨7,10,true,(819169/1000000)⟩, ⟨8,4,true,(168507/250000)⟩, ⟨9,3,true,(619117/1000000)⟩, ⟨10,3,true,(624759/1000000)⟩, ⟨11,5,false,(108381/125000)⟩, ⟨11,13,true,(12492/15625)⟩, ⟨12,0,false,(207479/500000)⟩, ⟨12,6,true,(23999/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((130707/1000000),(207479/500000)), ((194569/1000000),(512777/1000000)), ((329487/500000),(436729/500000)), ((624759/1000000),(871709/1000000)), ((168507/250000),(874509/1000000)), ((38523/62500),(108381/125000)), ((488749/1000000),(390883/500000)), ((388419/1000000),(679031/1000000)), ((178937/1000000),(410099/1000000)), ((207461/500000),(35337/50000)), ((819169/1000000),1), ((17097/125000),(7528/15625)), ((43753/250000),(489451/1000000)), ((12492/15625),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(488749/1000000)⟩, ⟨13,7,true,(388419/1000000)⟩, ⟨14,11,false,(7528/15625)⟩, ⟨15,8,true,(178937/1000000)⟩, ⟨16,9,false,(35337/50000)⟩, ⟨17,9,true,(207461/500000)⟩, ⟨18,7,false,(679031/1000000)⟩, ⟨19,8,false,(410099/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((34247/250000),(207479/500000)), ((194569/1000000),(512777/1000000)), ((168507/250000),(436729/500000)), ((624759/1000000),(108381/125000)), ((168507/250000),(436729/500000)), ((624759/1000000),(108381/125000)), ((489987/1000000),(195293/250000)), ((388419/1000000),(679031/1000000)), ((178937/1000000),(410099/1000000)), ((207461/500000),(35337/50000)), ((819169/1000000),1), ((34247/250000),(7528/15625)), ((43753/250000),(489451/1000000)), ((12492/15625),1)]
def cutGroup3 : List Cut := [⟨20,6,false,(195293/250000)⟩, ⟨21,6,true,(489987/1000000)⟩, ⟨22,3,false,(108381/125000)⟩, ⟨22,5,true,(624759/1000000)⟩, ⟨23,2,true,(168507/250000)⟩, ⟨23,4,false,(436729/500000)⟩, ⟨24,0,true,(34247/250000)⟩, ⟨25,11,true,(34247/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((137159/1000000),(410391/1000000)), ((211183/1000000),(512777/1000000)), ((168507/250000),(436307/500000)), ((624759/1000000),(866687/1000000)), ((168507/250000),(436307/500000)), ((624759/1000000),(866687/1000000)), ((489987/1000000),(195293/250000)), ((388419/1000000),(679031/1000000)), ((178937/1000000),(410099/1000000)), ((207461/500000),(35337/50000)), ((819169/1000000),1), ((34247/250000),(7528/15625)), ((43753/250000),(121169/250000)), ((12492/15625),1)]
def cutGroup4 : List Cut := [⟨26,2,false,(436307/500000)⟩, ⟨27,4,false,(436307/500000)⟩, ⟨28,3,false,(866687/1000000)⟩, ⟨29,5,false,(866687/1000000)⟩, ⟨0,0,true,(137159/1000000)⟩, ⟨1,1,true,(211183/1000000)⟩, ⟨2,0,false,(410391/1000000)⟩, ⟨3,12,false,(121169/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((137159/1000000),(410391/1000000)), ((211183/1000000),(255441/500000)), ((168507/250000),(217979/250000)), ((314231/500000),(866687/1000000)), ((677633/1000000),(436307/500000)), ((624759/1000000),(866687/1000000)), ((489987/1000000),(195293/250000)), ((388419/1000000),(679031/1000000)), ((178937/1000000),(410099/1000000)), ((207461/500000),(35337/50000)), ((104277/125000),1), ((35151/250000),(7528/15625)), ((180687/1000000),(121169/250000)), ((12492/15625),1)]
def cutGroup5 : List Cut := [⟨4,11,true,(35151/250000)⟩, ⟨5,1,false,(255441/500000)⟩, ⟨6,12,true,(180687/1000000)⟩, ⟨7,2,false,(217979/250000)⟩, ⟨7,10,true,(104277/125000)⟩, ⟨8,4,true,(677633/1000000)⟩, ⟨9,3,true,(156797/250000)⟩, ⟨10,3,true,(314231/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((137159/1000000),(410391/1000000)), ((211183/1000000),(255441/500000)), ((168507/250000),(217979/250000)), ((314231/500000),(866687/1000000)), ((677633/1000000),(436307/500000)), ((624759/1000000),(865593/1000000)), ((504361/1000000),(195293/250000)), ((50013/125000),(679031/1000000)), ((180879/1000000),(410099/1000000)), ((105647/250000),(43959/62500)), ((104277/125000),1), ((35151/250000),(58521/125000)), ((180687/1000000),(121169/250000)), ((404517/500000),1)]
def cutGroup6 : List Cut := [⟨11,5,false,(865593/1000000)⟩, ⟨11,13,true,(404517/500000)⟩, ⟨13,6,true,(504361/1000000)⟩, ⟨13,7,true,(50013/125000)⟩, ⟨14,11,false,(58521/125000)⟩, ⟨15,8,true,(180879/1000000)⟩, ⟨16,9,false,(43959/62500)⟩, ⟨17,9,true,(105647/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((8797/62500),(410391/1000000)), ((211183/1000000),(255441/500000)), ((677633/1000000),(217979/250000)), ((314231/500000),(865593/1000000)), ((677633/1000000),(217979/250000)), ((314231/500000),(865593/1000000)), ((504361/1000000),(779387/1000000)), ((50013/125000),(673837/1000000)), ((180879/1000000),(50851/125000)), ((105647/250000),(43959/62500)), ((104277/125000),1), ((35151/250000),(58521/125000)), ((180687/1000000),(121169/250000)), ((404517/500000),1)]
def cutGroup7 : List Cut := [⟨18,7,false,(673837/1000000)⟩, ⟨19,8,false,(50851/125000)⟩, ⟨20,6,false,(779387/1000000)⟩, ⟨22,3,false,(865593/1000000)⟩, ⟨22,5,true,(314231/500000)⟩, ⟨23,2,true,(677633/1000000)⟩, ⟨23,4,false,(217979/250000)⟩, ⟨24,0,true,(8797/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((140799/1000000),(204319/500000)), ((108331/500000),(255441/500000)), ((677633/1000000),(54481/62500)), ((314231/500000),(173083/200000)), ((677633/1000000),(54481/62500)), ((314231/500000),(173083/200000)), ((504361/1000000),(779387/1000000)), ((50013/125000),(673837/1000000)), ((180879/1000000),(50851/125000)), ((105647/250000),(43959/62500)), ((104277/125000),1), ((8797/62500),(58521/125000)), ((180687/1000000),(121169/250000)), ((404517/500000),1)]
def cutGroup8 : List Cut := [⟨25,11,true,(8797/62500)⟩, ⟨26,2,false,(54481/62500)⟩, ⟨27,4,false,(54481/62500)⟩, ⟨28,3,false,(173083/200000)⟩, ⟨29,5,false,(173083/200000)⟩, ⟨0,0,true,(140799/1000000)⟩, ⟨1,1,true,(108331/500000)⟩, ⟨2,0,false,(204319/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((140799/1000000),(204319/500000)), ((108331/500000),(127491/250000)), ((677633/1000000),(108931/125000)), ((629067/1000000),(173083/200000)), ((339527/500000),(54481/62500)), ((314231/500000),(173083/200000)), ((504361/1000000),(779387/1000000)), ((50013/125000),(673837/1000000)), ((180879/1000000),(50851/125000)), ((105647/250000),(43959/62500)), ((418991/500000),1), ((141977/1000000),(58521/125000)), ((7327/40000),(96423/200000)), ((404517/500000),1)]
def cutGroup9 : List Cut := [⟨3,12,false,(96423/200000)⟩, ⟨4,11,true,(141977/1000000)⟩, ⟨5,1,false,(127491/250000)⟩, ⟨6,12,true,(7327/40000)⟩, ⟨7,2,false,(108931/125000)⟩, ⟨7,10,true,(418991/500000)⟩, ⟨8,4,true,(339527/500000)⟩, ⟨9,3,true,(629067/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((140799/1000000),(204319/500000)), ((108331/500000),(127491/250000)), ((677633/1000000),(108931/125000)), ((629561/1000000),(173083/200000)), ((339527/500000),(54481/62500)), ((314231/500000),(27029/31250)), ((513767/1000000),(779387/1000000)), ((404961/1000000),(673837/1000000)), ((36391/200000),(50851/125000)), ((105647/250000),(10953/15625)), ((418991/500000),1), ((141977/1000000),(465951/1000000)), ((7327/40000),(96423/200000)), ((101653/125000),1)]
def cutGroup10 : List Cut := [⟨10,3,true,(629561/1000000)⟩, ⟨11,5,false,(27029/31250)⟩, ⟨11,13,true,(101653/125000)⟩, ⟨13,6,true,(513767/1000000)⟩, ⟨13,7,true,(404961/1000000)⟩, ⟨14,11,false,(465951/1000000)⟩, ⟨15,8,true,(36391/200000)⟩, ⟨16,9,false,(10953/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((140799/1000000),(204319/500000)), ((108331/500000),(127491/250000)), ((339527/500000),(108931/125000)), ((629561/1000000),(27029/31250)), ((339527/500000),(108931/125000)), ((629561/1000000),(27029/31250)), ((513767/1000000),(155723/200000)), ((404961/1000000),(134329/200000)), ((36391/200000),(202539/500000)), ((213417/500000),(10953/15625)), ((418991/500000),1), ((141977/1000000),(465951/1000000)), ((7327/40000),(96423/200000)), ((101653/125000),1)]
def cutGroup11 : List Cut := [⟨17,9,true,(213417/500000)⟩, ⟨18,7,false,(134329/200000)⟩, ⟨19,8,false,(202539/500000)⟩, ⟨20,6,false,(155723/200000)⟩, ⟨22,3,false,(27029/31250)⟩, ⟨22,5,true,(629561/1000000)⟩, ⟨23,2,true,(339527/500000)⟩, ⟨23,4,false,(108931/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,0,true,(142031/1000000)⟩, ⟨25,11,true,(142031/1000000)⟩, ⟨26,2,false,(871351/1000000)⟩, ⟨27,4,false,(871351/1000000)⟩, ⟨28,3,false,(864861/1000000)⟩, ⟨29,5,false,(864861/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  exact coordinate_bounds p hbox hs hstate62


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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpmpp.bounds_hold p hc  hAFP hAFQ hAEP hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAQS hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmpmppmmp
