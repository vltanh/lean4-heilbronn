module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpm

/-! The scalar contradiction of the BC/FS route Rpmmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmmp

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (3,7,9) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8878856289/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((13079164761/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-74538651/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7424366693/2008000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1896115887031/110440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((57581119561511/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩]) ht7 (by rfl)
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,7,9) true) :=
    Plucker.infer_sound (p := ⟨3,0,6,7,9⟩) ht17
      (by decide : Plucker.infer ⟨3,0,6,7,9⟩ tb17 = some (Bracket.fact (3,7,9) true))
  let tb18 := (Bracket.fact (3,7,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨379, false, (7893131362250289/15750250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (1278449219558399/1968781250000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (313490625337/2008000000000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (10472935139699/31375000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (1100634845077/6275000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (6519046461/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((6519046461/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (17697211/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((17697211/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (7893131362250289/15750250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((7893131362250289/15750250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (1278449219558399/1968781250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1278449219558399/1968781250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((11653351101/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (313490625337/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-313490625337/2008000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (13677789/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13677789/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (10472935139699/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-10472935139699/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (320137699773/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-320137699773/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10257793639/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10257793639/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (1100634845077/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-1100634845077/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [[(-1,[345, 139]), (-1,[134, 359]), (1,[349, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(1,[346, 379]), (-1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(1,[356, 379]), (-1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(-1,[234, 57]), (-1,[347, 25]), (1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 5 6 8
def clause : Clause := [[(-1,[356, 248]), (1,[568, 234]), (-1,[368, 245]), (-1,[358, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(-1,[367, 249]), (1,[679, 234]), (-1,[379, 246]), (-1,[369, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 1 3 5 7 9
def clause : Clause := [[(-1,[357, 129]), (-1,[579, 123]), (-1,[379, 125]), (1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (1,[469, 235]), (-1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 4 5 6
def clause : Clause := [[(-1,[45, 369]), (-1,[456, 39]), (1,[56, 349]), (-1,[46, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (1,[379]), (-1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(-1,[356, 579]), (1,[357, 569]), (-1,[359, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 1 3 5 7 9
def clause : Clause := [[(-1,[357, 19]), (-1,[579, 13]), (-1,[379, 15]), (1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(1,[135, 269]), (-1,[159, 236]), (-1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(1,[36, 379]), (-1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,6,7,9⟩
def clause : Clause := [[(1,[236, 379]), (-1,[237, 369]), (-1,[239, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (1,[679, 35]), (-1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(1,[135, 579]), (-1,[357, 159]), (-1,[359, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(1,[35, 469]), (-1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(-1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 6 0 2 3 1
def clause : Clause := [[(-1,[23, 156]), (1,[123, 56]), (-1,[13, 256]), (-1,[12, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(-1,[23, 157]), (-1,[123, 57]), (1,[13, 257]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,0,2,6,7⟩
def clause : Clause := [[(-1,[25, 567]), (1,[56, 257]), (-1,[57, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 4 0 3 5 1
def clause : Clause := [[(1,[35, 124]), (-1,[135, 24]), (-1,[15, 234]), (-1,[13, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 3 6 0 1 7 9
def clause : Clause := [[(-1,[17, 369]), (-1,[179, 36]), (1,[79, 136]), (-1,[19, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (1,[239, 56]), (-1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,2,5,1⟩
def clause : Clause := [[(-1,[26, 156]), (1,[56, 126]), (-1,[16, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(1,[24, 56]), (-1,[25, 46]), (-1,[26, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [[(1,[45, 146]), (-1,[14, 456]), (-1,[46, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨5,0,2,1,6⟩
def clause : Clause := [[(-1,[25, 156]), (-1,[15, 256]), (1,[56, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨5,0,2,6,9⟩
def clause : Clause := [[(-1,[25, 569]), (1,[56, 259]), (-1,[59, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [[(-1,[357, 179]), (1,[137, 579]), (-1,[379, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 5 3 6 7 9
def clause : Clause := [[(-1,[367, 259]), (1,[679, 235]), (-1,[379, 256]), (-1,[369, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 4 6 0 3 1 7
def clause : Clause := [[(-1,[13, 467]), (-1,[137, 46]), (-1,[17, 346]), (1,[37, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 5 1 0 3 7 9
def clause : Clause := [[(-1,[37, 159]), (-1,[379, 15]), (1,[79, 135]), (-1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 1 7 0 2 5 6
def clause : Clause := [[(-1,[25, 167]), (-1,[256, 17]), (1,[56, 127]), (-1,[26, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 1 7 0 4 5 6
def clause : Clause := [[(1,[45, 167]), (-1,[456, 17]), (-1,[56, 147]), (-1,[46, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [[(1,[245, 167]), (-1,[456, 127]), (-1,[256, 147]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 7 9 0 2 5 6
def clause : Clause := [[(-1,[25, 679]), (-1,[256, 79]), (1,[56, 279]), (-1,[26, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(-1,[124]), (1,[126]), (-1,[246]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(1,[24, 256]), (-1,[25, 246]), (-1,[26, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨3,2,1,6,8⟩
def clause : Clause := [[(-1,[123, 368]), (1,[236, 138]), (-1,[238, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(-1,[24, 146]), (-1,[14, 246]), (1,[46, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨4,0,5,6,8⟩
def clause : Clause := [[(-1,[45, 468]), (-1,[46, 458]), (1,[48, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨5,0,2,4,6⟩
def clause : Clause := [[(-1,[25, 456]), (-1,[45, 256]), (1,[56, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(1,[35, 456]), (-1,[45, 356]), (-1,[56, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    signed_clause hs C124.terms (by
      have h := p.upper_area.2
      norm_num [C124.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 64, 26], ⟨17, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [6, 34, 23], ⟨357, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [76, 67, 73, 70, 22], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 3, [77, 46, 0, 62, 21], ⟨123, true, (10833/100000)⟩⟩, ⟨.polynomial 4, [78, 44, 70, 63, 22], ⟨239, true, (32367/250000)⟩⟩, ⟨.polynomial 5, [61, 45, 0, 46, 16], ⟨389, true, (12713/125000)⟩⟩, ⟨.polynomial 6, [53, 43, 52, 46, 12], ⟨349, true, (179141/500000)⟩⟩, ⟨.polynomial 7, [54, 1, 51, 47, 14], ⟨358, true, (93307/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (93307/1000000)⟩, ⟨349, true, (179141/500000)⟩, ⟨389, true, (12713/125000)⟩, ⟨239, true, (32367/250000)⟩, ⟨123, true, (10833/100000)⟩, ⟨13, true, (54497/500000)⟩, ⟨357, false, (380989/1000000)⟩, ⟨17, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 42, 1, 44, 10], ⟨346, true, (4773/50000)⟩⟩, ⟨.polynomial 9, [52, 45, 51, 48, 13], ⟨356, true, (14089/125000)⟩⟩, ⟨.polynomial 10, [53, 44, 0, 47, 15], ⟨136, true, (19927/200000)⟩⟩, ⟨.polynomial 11, [53, 45, 51, 47, 13], ⟨356, true, (2282/15625)⟩⟩, ⟨.polynomial 12, [80, 44, 77, 59, 18], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 13, [81, 39, 77, 56, 11], ⟨15, true, (298699/1000000)⟩⟩, ⟨.polynomial 13, [82, 40, 78, 57, 29], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 14, [83, 37, 79, 55, 13], ⟨59, true, (298699/1000000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (298699/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨15, true, (298699/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨356, true, (2282/15625)⟩, ⟨136, true, (19927/200000)⟩, ⟨356, true, (14089/125000)⟩, ⟨346, true, (4773/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [87, 59, 2, 12, 25], ⟨13, true, (23149/200000)⟩⟩, ⟨.polynomial 16, [83, 42, 80, 57, 30], ⟨139, true, (30627/250000)⟩⟩, ⟨.polynomial 17, [78, 82, 63, 90, 75, 5, 36], ⟨247, true, (126719/1000000)⟩⟩, ⟨.polynomial 18, [44, 79, 1, 74, 59, 73, 25], ⟨249, true, (421061/1000000)⟩⟩, ⟨.polynomial 19, [8, 72, 55, 75, 12, 73, 32], ⟨568, true, (9783/100000)⟩⟩, ⟨.polynomial 20, [10, 2, 57, 75, 59, 74, 33], ⟨167, true, (6203/50000)⟩⟩, ⟨.polynomial 21, [58, 2, 55, 75, 56, 3, 34], ⟨679, true, (58251/500000)⟩⟩, ⟨.polynomial 22, [8, 72, 45, 19, 56, 74, 28], ⟨127, true, (39589/250000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (39589/250000)⟩, ⟨679, true, (58251/500000)⟩, ⟨167, true, (6203/50000)⟩, ⟨568, true, (9783/100000)⟩, ⟨249, true, (421061/1000000)⟩, ⟨247, true, (126719/1000000)⟩, ⟨139, true, (30627/250000)⟩, ⟨13, true, (23149/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [71, 94, 11, 82, 92, 77, 43], ⟨256, true, (6057/62500)⟩⟩, ⟨.polynomial 24, [68, 95, 11, 83, 8, 0, 43], ⟨126, true, (118127/1000000)⟩⟩, ⟨.polynomial 25, [66, 96, 10, 84, 92, 1, 44], ⟨269, true, (124723/1000000)⟩⟩, ⟨.polynomial 26, [74, 1, 59, 85, 70, 80, 35], ⟨256, true, (29971/250000)⟩⟩, ⟨.polynomial 27, [101, 16, 81, 96, 98, 75, 39], ⟨46, true, (22367/200000)⟩⟩, ⟨.polynomial 28, [82, 69, 2, 76, 9, 17, 40], ⟨469, true, (187839/1000000)⟩⟩, ⟨.polynomial 29, [17, 64, 61, 96, 1, 70, 37], ⟨56, true, (68533/500000)⟩⟩, ⟨.polynomial 30, [17, 64, 57, 97, 95, 13, 36], ⟨17, true, (147469/1000000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (147469/1000000)⟩, ⟨56, true, (68533/500000)⟩, ⟨469, true, (187839/1000000)⟩, ⟨46, true, (22367/200000)⟩, ⟨256, true, (29971/250000)⟩, ⟨269, true, (124723/1000000)⟩, ⟨126, true, (118127/1000000)⟩, ⟨256, true, (6057/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [100, 53, 18, 65, 15, 54, 38], ⟨79, true, (163561/1000000)⟩⟩, ⟨.polynomial 32, [100, 4, 24], ⟨34, true, (60059/200000)⟩⟩, ⟨.polynomial 33, [98, 2, 60], ⟨15, true, (333469/1000000)⟩⟩, ⟨.polynomial 34, [4, 96, 14], ⟨58, true, (40987/125000)⟩⟩, ⟨.polynomial 35, [94, 89, 27], ⟨234, true, (14073/50000)⟩⟩, ⟨.polynomial 36, [95, 9, 25], ⟨235, true, (89733/250000)⟩⟩, ⟨.polynomial 37, [88, 14, 64], ⟨125, true, (86089/250000)⟩⟩, ⟨.polynomial 38, [11, 87, 18], ⟨258, true, (155357/500000)⟩⟩]
def state4 : List Endpoint := [⟨258, true, (155357/500000)⟩, ⟨125, true, (86089/250000)⟩, ⟨235, true, (89733/250000)⟩, ⟨234, true, (14073/50000)⟩, ⟨58, true, (40987/125000)⟩, ⟨15, true, (333469/1000000)⟩, ⟨34, true, (60059/200000)⟩, ⟨79, true, (163561/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨258, true, (155357/500000)⟩, ⟨125, true, (86089/250000)⟩, ⟨235, true, (89733/250000)⟩, ⟨234, true, (14073/50000)⟩, ⟨58, true, (40987/125000)⟩, ⟨15, true, (333469/1000000)⟩, ⟨34, true, (60059/200000)⟩, ⟨79, true, (163561/1000000)⟩, ⟨17, true, (147469/1000000)⟩, ⟨56, true, (68533/500000)⟩, ⟨469, true, (187839/1000000)⟩, ⟨46, true, (22367/200000)⟩, ⟨256, true, (29971/250000)⟩, ⟨269, true, (124723/1000000)⟩, ⟨127, true, (39589/250000)⟩, ⟨679, true, (58251/500000)⟩, ⟨167, true, (6203/50000)⟩, ⟨139, true, (30627/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨356, true, (2282/15625)⟩, ⟨136, true, (19927/200000)⟩, ⟨346, true, (4773/50000)⟩, ⟨358, true, (93307/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 22, 25, 27, 28, 29, 31, 32, 39, 40, 41, 43, 45, 46, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 80, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [22, 51, 10], ⟨349, true, (376299/1000000)⟩⟩, ⟨.polynomial 40, [19, 29, 42], ⟨379, false, (12189/25000)⟩⟩, ⟨.polynomial 41, [23, 55, 18], ⟨137, true, (63339/200000)⟩⟩, ⟨.polynomial 42, [56, 54, 18], ⟨379, true, (151251/500000)⟩⟩, ⟨.polynomial 43, [47, 45, 19], ⟨569, true, (151251/500000)⟩⟩, ⟨.polynomial 44, [8], ⟨123, true, (14073/50000)⟩⟩, ⟨.polynomial 45, [11], ⟨13, true, (333469/1000000)⟩⟩, ⟨.polynomial 46, [57], ⟨134, false, (721/1000)⟩⟩]
def state5 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (333469/1000000)⟩, ⟨123, true, (14073/50000)⟩, ⟨569, true, (151251/500000)⟩, ⟨379, true, (151251/500000)⟩, ⟨137, true, (63339/200000)⟩, ⟨379, false, (12189/25000)⟩, ⟨349, true, (376299/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [44, 61, 76, 79, 12, 31, 50], ⟨568, true, (122563/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [44, 54, 17, 79, 47, 46], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,9, false⟩, [45, 55, 18, 80, 43, 79], ⟨79, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [46, 56, 19, 81, 88, 76, 75], ⟨247, true, (102063/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [47, 57, 20, 82, 18, 70, 69], ⟨347, true, (192443/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [48, 58, 21, 83, 6, 42], ⟨137, false, (582489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 5, 81, 23, 92, 16, 80], ⟨236, true, (1894/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [48, 56, 22, 85, 89, 27, 28], ⟨267, true, (26033/250000)⟩⟩]
def state6 : List Endpoint := [⟨267, true, (26033/250000)⟩, ⟨236, true, (1894/15625)⟩, ⟨137, false, (582489/1000000)⟩, ⟨347, true, (192443/1000000)⟩, ⟨247, true, (102063/500000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨568, true, (122563/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [48, 38, 79, 1, 92, 88, 35], ⟨56, true, (230123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 39, 80, 2, 18, 72, 67], ⟨156, true, (346931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 40, 81, 3, 79, 36, 67], ⟨567, true, (1628/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [51, 41, 82, 4, 33, 16, 66], ⟨167, true, (66987/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [51, 40, 32, 5, 82, 76, 68], ⟨468, true, (32269/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,8, true⟩, [51, 74, 5, 6, 21, 44, 63], ⟨568, true, (61863/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 4, 43, 42, 94, 15], ⟨36, true, (4631/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [51, 18, 74, 43, 101, 99, 96], ⟨26, true, (102963/1000000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (102963/1000000)⟩, ⟨36, true, (4631/40000)⟩, ⟨568, true, (61863/500000)⟩, ⟨468, true, (32269/250000)⟩, ⟨167, true, (66987/500000)⟩, ⟨567, true, (1628/15625)⟩, ⟨156, true, (346931/1000000)⟩, ⟨56, true, (230123/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [52, 19, 75, 44, 17, 29, 93], ⟨16, true, (27413/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [53, 20, 76, 45, 19, 26, 85], ⟨126, true, (39951/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [54, 21, 77, 46, 81, 43], ⟨136, true, (4379/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [55, 68, 23, 45, 105, 103, 100], ⟨27, true, (125407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [56, 69, 24, 46, 21, 33, 97], ⟨17, true, (27413/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [57, 70, 25, 47, 23, 30, 89], ⟨127, true, (108627/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [16, 10, 83, 3, 88, 80, 79], ⟨456, true, (129713/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [29, 46, 82, 84, 18, 30], ⟨346, true, (21697/200000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (21697/200000)⟩, ⟨456, true, (129713/1000000)⟩, ⟨127, true, (108627/500000)⟩, ⟨17, true, (27413/125000)⟩, ⟨27, true, (125407/1000000)⟩, ⟨136, true, (4379/40000)⟩, ⟨126, true, (39951/200000)⟩, ⟨16, true, (27413/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (21697/200000)⟩, ⟨456, true, (129713/1000000)⟩, ⟨127, true, (108627/500000)⟩, ⟨17, true, (27413/125000)⟩, ⟨27, true, (125407/1000000)⟩, ⟨136, true, (4379/40000)⟩, ⟨126, true, (39951/200000)⟩, ⟨16, true, (27413/125000)⟩, ⟨26, true, (102963/1000000)⟩, ⟨36, true, (4631/40000)⟩, ⟨568, true, (61863/500000)⟩, ⟨468, true, (32269/250000)⟩, ⟨167, true, (66987/500000)⟩, ⟨567, true, (1628/15625)⟩, ⟨56, true, (230123/1000000)⟩, ⟨236, true, (1894/15625)⟩, ⟨347, true, (192443/1000000)⟩, ⟨247, true, (102063/500000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (333469/1000000)⟩, ⟨123, true, (14073/50000)⟩, ⟨379, true, (151251/500000)⟩, ⟨379, false, (12189/25000)⟩, ⟨469, true, (187839/1000000)⟩, ⟨46, true, (22367/200000)⟩, ⟨679, true, (58251/500000)⟩, ⟨139, true, (30627/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨358, true, (93307/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 24, 25, 26, 28, 30, 42, 43, 47, 49, 50, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 101, 102, 104, 105, 107, 108, 109, 110] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [24, 27, 54, 56, 29, 57], ⟨356, true, (165267/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [25, 28, 55, 57, 21, 51, 50], ⟨146, false, (205233/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 50, 52, 54, 28, 16, 9], ⟨67, true, (149057/1000000)⟩⟩, ⟨.polynomial 47, [61, 37], ⟨158, true, (322933/1000000)⟩⟩, ⟨.polynomial 48, [13, 1, 60], ⟨37, true, (44729/125000)⟩⟩, ⟨.polynomial 0, [75, 8, 53], ⟨15, true, (50663/125000)⟩⟩, ⟨.polynomial 49, [20, 74, 16], ⟨58, true, (446849/1000000)⟩⟩, ⟨.polynomial 50, [22, 72, 7], ⟨234, true, (322701/1000000)⟩⟩]
def state9 : List Endpoint := [⟨234, true, (322701/1000000)⟩, ⟨58, true, (446849/1000000)⟩, ⟨15, true, (50663/125000)⟩, ⟨37, true, (44729/125000)⟩, ⟨158, true, (322933/1000000)⟩, ⟨67, true, (149057/1000000)⟩, ⟨146, false, (205233/500000)⟩, ⟨356, true, (165267/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [73, 70, 19], ⟨248, true, (78769/250000)⟩⟩, ⟨.polynomial 52, [73, 11, 57], ⟨125, true, (201627/500000)⟩⟩, ⟨.polynomial 53, [10, 64, 35], ⟨349, true, (97331/250000)⟩⟩, ⟨.polynomial 54, [46, 10, 65], ⟨569, false, (247361/500000)⟩⟩, ⟨.polynomial 55, [17, 68, 24], ⟨137, true, (336449/1000000)⟩⟩, ⟨.polynomial 56, [84, 41, 34, 70, 49], ⟨39, true, (33807/100000)⟩⟩, ⟨.polynomial 57, [85, 68, 0, 13, 49], ⟨36, true, (69809/500000)⟩⟩, ⟨.polynomial 58, [37, 45, 82, 73, 52], ⟨138, true, (120591/1000000)⟩⟩]
def state10 : List Endpoint := [⟨138, true, (120591/1000000)⟩, ⟨36, true, (69809/500000)⟩, ⟨39, true, (33807/100000)⟩, ⟨137, true, (336449/1000000)⟩, ⟨569, false, (247361/500000)⟩, ⟨349, true, (97331/250000)⟩, ⟨125, true, (201627/500000)⟩, ⟨248, true, (78769/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [77, 0, 75, 74, 36], ⟨358, true, (55087/500000)⟩⟩, ⟨.polynomial 8, [33, 71, 6, 73, 41], ⟨346, true, (110969/1000000)⟩⟩, ⟨.polynomial 10, [76, 72, 17, 46, 53], ⟨136, true, (56301/500000)⟩⟩, ⟨.polynomial 60, [85, 20, 84, 72, 17], ⟨245, true, (105183/500000)⟩⟩, ⟨.polynomial 12, [91, 73, 14, 81, 56], ⟨45, true, (14107/62500)⟩⟩, ⟨.polynomial 61, [91, 17, 14, 69, 62], ⟨578, true, (108471/1000000)⟩⟩, ⟨.polynomial 62, [21, 68, 79, 35, 10], ⟨357, true, (44307/250000)⟩⟩, ⟨.polynomial 16, [9, 70, 92, 80, 62], ⟨139, true, (14543/100000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (14543/100000)⟩, ⟨357, true, (44307/250000)⟩, ⟨578, true, (108471/1000000)⟩, ⟨45, true, (14107/62500)⟩, ⟨245, true, (105183/500000)⟩, ⟨136, true, (56301/500000)⟩, ⟨346, true, (110969/1000000)⟩, ⟨358, true, (55087/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [1, 93, 70, 45, 47, 18, 59], ⟨17, true, (2259/10000)⟩⟩, ⟨.polynomial 64, [86, 0, 78, 20, 85, 95, 61], ⟨47, true, (191989/1000000)⟩⟩, ⟨.polynomial 18, [73, 18, 2, 6, 83, 92, 62], ⟨249, true, (87569/200000)⟩⟩, ⟨.polynomial 19, [26, 18, 82, 7, 10, 92, 65], ⟨568, true, (24813/200000)⟩⟩, ⟨.polynomial 20, [9, 45, 84, 94, 15, 93, 66], ⟨167, true, (147851/1000000)⟩⟩, ⟨.polynomial 21, [85, 2, 52, 94, 83, 46, 67], ⟨679, true, (66543/500000)⟩⟩, ⟨.polynomial 22, [7, 93, 76, 52, 53, 20, 65], ⟨127, true, (218653/1000000)⟩⟩, ⟨.polynomial 26, [92, 37, 84, 46, 89, 96, 51], ⟨256, true, (170641/1000000)⟩⟩]
def state12 : List Endpoint := [⟨256, true, (170641/1000000)⟩, ⟨127, true, (218653/1000000)⟩, ⟨679, true, (66543/500000)⟩, ⟨167, true, (147851/1000000)⟩, ⟨568, true, (24813/200000)⟩, ⟨249, true, (87569/200000)⟩, ⟨47, true, (191989/1000000)⟩, ⟨17, true, (2259/10000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨256, true, (170641/1000000)⟩, ⟨127, true, (218653/1000000)⟩, ⟨679, true, (66543/500000)⟩, ⟨167, true, (147851/1000000)⟩, ⟨568, true, (24813/200000)⟩, ⟨249, true, (87569/200000)⟩, ⟨47, true, (191989/1000000)⟩, ⟨17, true, (2259/10000)⟩, ⟨139, true, (14543/100000)⟩, ⟨357, true, (44307/250000)⟩, ⟨578, true, (108471/1000000)⟩, ⟨45, true, (14107/62500)⟩, ⟨245, true, (105183/500000)⟩, ⟨136, true, (56301/500000)⟩, ⟨346, true, (110969/1000000)⟩, ⟨358, true, (55087/500000)⟩, ⟨36, true, (69809/500000)⟩, ⟨39, true, (33807/100000)⟩, ⟨569, false, (247361/500000)⟩, ⟨15, true, (50663/125000)⟩, ⟨356, true, (165267/1000000)⟩, ⟨456, true, (129713/1000000)⟩, ⟨27, true, (125407/1000000)⟩, ⟨126, true, (39951/200000)⟩, ⟨26, true, (102963/1000000)⟩, ⟨567, true, (1628/15625)⟩, ⟨56, true, (230123/1000000)⟩, ⟨236, true, (1894/15625)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (333469/1000000)⟩, ⟨123, true, (14073/50000)⟩, ⟨379, true, (151251/500000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 26, 31, 33, 36, 38, 40, 45, 46, 47, 50, 51, 52, 53, 54, 55, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [48, 27, 8, 0, 58, 23, 37], ⟨269, true, (99669/500000)⟩⟩, ⟨.polynomial 27, [75, 21, 65, 71, 25, 62, 39], ⟨46, true, (11757/100000)⟩⟩, ⟨.polynomial 66, [67, 22, 25, 63, 66, 61, 40], ⟨146, true, (220681/1000000)⟩⟩, ⟨.polynomial 28, [67, 61, 2, 64, 8, 23, 41], ⟨469, true, (214509/1000000)⟩⟩, ⟨.polynomial 67, [16, 17, 25, 36, 68, 63, 34], ⟨256, true, (173007/1000000)⟩⟩, ⟨.polynomial 68, [31, 38, 30, 22, 74, 60, 41], ⟨67, true, (75357/500000)⟩⟩, ⟨.polynomial 31, [76, 52, 25, 39, 37, 53, 43], ⟨79, true, (28933/125000)⟩⟩, ⟨.polynomial 32, [23, 5, 21], ⟨34, true, (368157/1000000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (368157/1000000)⟩, ⟨79, true, (28933/125000)⟩, ⟨67, true, (75357/500000)⟩, ⟨256, true, (173007/1000000)⟩, ⟨469, true, (214509/1000000)⟩, ⟨146, true, (220681/1000000)⟩, ⟨46, true, (11757/100000)⟩, ⟨269, true, (99669/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [24, 34, 28], ⟨35, true, (16719/31250)⟩⟩, ⟨.polynomial 70, [25, 3, 66], ⟨37, true, (95833/250000)⟩⟩, ⟨.polynomial 33, [79, 17, 59], ⟨15, true, (4119/10000)⟩⟩, ⟨.polynomial 34, [37, 78, 15], ⟨58, true, (111797/250000)⟩⟩, ⟨.polynomial 35, [39, 76, 26], ⟨234, true, (65037/200000)⟩⟩, ⟨.polynomial 36, [40, 8, 33], ⟨235, true, (45949/100000)⟩⟩, ⟨.polynomial 37, [77, 15, 63], ⟨125, true, (404653/1000000)⟩⟩, ⟨.polynomial 71, [29, 28, 12], ⟨134, true, (111063/250000)⟩⟩]
def state14 : List Endpoint := [⟨134, true, (111063/250000)⟩, ⟨125, true, (404653/1000000)⟩, ⟨235, true, (45949/100000)⟩, ⟨234, true, (65037/200000)⟩, ⟨58, true, (111797/250000)⟩, ⟨15, true, (4119/10000)⟩, ⟨37, true, (95833/250000)⟩, ⟨35, true, (16719/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [30, 71, 12], ⟨349, true, (209239/500000)⟩⟩, ⟨.polynomial 41, [30, 74, 20], ⟨137, true, (353453/1000000)⟩⟩, ⟨.polynomial 42, [75, 73, 20], ⟨379, true, (159543/500000)⟩⟩, ⟨.polynomial 43, [44, 66, 21], ⟨569, true, (165139/500000)⟩⟩, ⟨.polynomial 44, [7], ⟨123, true, (65037/200000)⟩⟩, ⟨.polynomial 45, [10], ⟨13, true, (4119/10000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 36, 20, 38, 91, 31, 75], ⟨567, true, (104983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [52, 80, 17, 39, 11, 38, 33], ⟨568, true, (152427/1000000)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (152427/1000000)⟩, ⟨567, true, (104983/1000000)⟩, ⟨13, true, (4119/10000)⟩, ⟨123, true, (65037/200000)⟩, ⟨569, true, (165139/500000)⟩, ⟨379, true, (159543/500000)⟩, ⟨137, true, (353453/1000000)⟩, ⟨349, true, (209239/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 73, 31, 93, 98, 36, 89], ⟨247, true, (44131/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 74, 32, 94, 17, 86, 9], ⟨347, true, (25397/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [68, 75, 33, 95, 4, 63], ⟨137, false, (571437/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [69, 76, 34, 96, 44, 63, 35], ⟨379, false, (472649/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [70, 77, 35, 97, 26, 49, 25], ⟨467, true, (27251/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 5, 96, 55, 104, 15, 95], ⟨236, true, (65943/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [70, 77, 23, 99, 54, 25, 29], ⟨267, true, (35277/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 45, 95, 1, 104, 22, 42], ⟨56, true, (117493/500000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (117493/500000)⟩, ⟨267, true, (35277/250000)⟩, ⟨236, true, (65943/500000)⟩, ⟨467, true, (27251/200000)⟩, ⟨379, false, (472649/1000000)⟩, ⟨137, false, (571437/1000000)⟩, ⟨347, true, (25397/125000)⟩, ⟨247, true, (44131/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨56, true, (117493/500000)⟩, ⟨267, true, (35277/250000)⟩, ⟨236, true, (65943/500000)⟩, ⟨467, true, (27251/200000)⟩, ⟨379, false, (472649/1000000)⟩, ⟨137, false, (571437/1000000)⟩, ⟨347, true, (25397/125000)⟩, ⟨247, true, (44131/200000)⟩, ⟨567, true, (104983/1000000)⟩, ⟨13, true, (4119/10000)⟩, ⟨123, true, (65037/200000)⟩, ⟨569, true, (165139/500000)⟩, ⟨379, true, (159543/500000)⟩, ⟨137, true, (353453/1000000)⟩, ⟨349, true, (209239/500000)⟩, ⟨125, true, (404653/1000000)⟩, ⟨15, true, (4119/10000)⟩, ⟨37, true, (95833/250000)⟩, ⟨35, true, (16719/31250)⟩, ⟨256, true, (173007/1000000)⟩, ⟨469, true, (214509/1000000)⟩, ⟨146, true, (220681/1000000)⟩, ⟨127, true, (218653/1000000)⟩, ⟨679, true, (66543/500000)⟩, ⟨47, true, (191989/1000000)⟩, ⟨139, true, (14543/100000)⟩, ⟨357, true, (44307/250000)⟩, ⟨136, true, (56301/500000)⟩, ⟨346, true, (110969/1000000)⟩, ⟨358, true, (55087/500000)⟩, ⟨569, false, (247361/500000)⟩, ⟨356, true, (165267/1000000)⟩, ⟨27, true, (125407/1000000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 27, 28, 29, 33, 34, 38, 40, 41, 45, 46, 47, 50, 52, 54, 60, 61, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [41, 28, 66, 2, 32, 17, 24], ⟨67, true, (10941/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [42, 29, 67, 3, 16, 62, 57], ⟨156, true, (71721/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [43, 30, 68, 4, 24, 15, 55], ⟨167, true, (150827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [38, 24, 30, 31, 78, 77, 75], ⟨26, true, (6473/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 2, 31, 35, 22, 13], ⟨36, true, (146397/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [43, 16, 62, 36, 66, 30], ⟨136, true, (117633/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [44, 55, 18, 32, 81, 79, 77], ⟨27, true, (7949/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 56, 19, 33, 16, 23, 76], ⟨17, true, (267523/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (267523/1000000)⟩, ⟨27, true, (7949/62500)⟩, ⟨136, true, (117633/1000000)⟩, ⟨36, true, (146397/1000000)⟩, ⟨26, true, (6473/62500)⟩, ⟨167, true, (150827/1000000)⟩, ⟨156, true, (71721/200000)⟩, ⟨67, true, (10941/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [46, 57, 20, 34, 18, 23, 72], ⟨127, true, (126871/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [14, 6, 68, 3, 72, 65, 64], ⟨456, true, (65661/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [14, 33, 67, 69, 16, 24], ⟨346, true, (61159/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [15, 34, 68, 70, 37, 71], ⟨356, true, (6857/40000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [16, 35, 69, 71, 47, 65, 64], ⟨146, false, (40067/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [43, 36, 62, 21, 1, 73], ⟨357, true, (22437/125000)⟩⟩, ⟨.polynomial 72, [9, 14, 2], ⟨35, true, (69101/125000)⟩⟩, ⟨.polynomial 48, [10, 14, 74], ⟨37, true, (414453/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (414453/1000000)⟩, ⟨35, true, (69101/125000)⟩, ⟨357, true, (22437/125000)⟩, ⟨146, false, (40067/100000)⟩, ⟨356, true, (6857/40000)⟩, ⟨346, true, (61159/500000)⟩, ⟨456, true, (65661/500000)⟩, ⟨127, true, (126871/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 0, [86, 8, 67], ⟨15, true, (453523/1000000)⟩⟩, ⟨.polynomial 50, [19, 83, 6], ⟨234, true, (86801/250000)⟩⟩, ⟨.polynomial 73, [20, 37, 6], ⟨235, true, (238159/500000)⟩⟩, ⟨.polynomial 74, [21, 20, 78], ⟨237, true, (182997/500000)⟩⟩, ⟨.polynomial 52, [85, 11, 71], ⟨125, true, (219871/500000)⟩⟩, ⟨.polynomial 75, [10, 15, 42], ⟨134, true, (57579/125000)⟩⟩, ⟨.polynomial 53, [11, 79, 42], ⟨349, true, (429827/1000000)⟩⟩, ⟨.polynomial 54, [61, 11, 80], ⟨569, false, (122141/250000)⟩⟩]
def state19 : List Endpoint := [⟨569, false, (122141/250000)⟩, ⟨349, true, (429827/1000000)⟩, ⟨134, true, (57579/125000)⟩, ⟨125, true, (219871/500000)⟩, ⟨237, true, (182997/500000)⟩, ⟨235, true, (238159/500000)⟩, ⟨234, true, (86801/250000)⟩, ⟨15, true, (453523/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [18, 83, 21], ⟨137, true, (18073/50000)⟩⟩, ⟨.polynomial 56, [10, 50, 34, 85, 64], ⟨39, true, (417861/1000000)⟩⟩, ⟨.polynomial 76, [10, 83, 0, 85, 30], ⟨36, true, (20471/125000)⟩⟩, ⟨.polynomial 58, [37, 56, 95, 88, 67], ⟨138, true, (66647/500000)⟩⟩, ⟨.polynomial 77, [9, 53, 38, 88, 67], ⟨239, true, (33651/100000)⟩⟩, ⟨.polynomial 78, [9, 86, 0, 88, 33], ⟨236, true, (138227/1000000)⟩⟩, ⟨.polynomial 59, [93, 2, 92, 91, 65], ⟨358, true, (2247/20000)⟩⟩, ⟨.polynomial 8, [37, 88, 8, 90, 35], ⟨346, true, (124551/1000000)⟩⟩]
def state20 : List Endpoint := [⟨346, true, (124551/1000000)⟩, ⟨358, true, (2247/20000)⟩, ⟨236, true, (138227/1000000)⟩, ⟨239, true, (33651/100000)⟩, ⟨138, true, (66647/500000)⟩, ⟨36, true, (20471/125000)⟩, ⟨39, true, (417861/1000000)⟩, ⟨137, true, (18073/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨346, true, (124551/1000000)⟩, ⟨358, true, (2247/20000)⟩, ⟨236, true, (138227/1000000)⟩, ⟨239, true, (33651/100000)⟩, ⟨36, true, (20471/125000)⟩, ⟨39, true, (417861/1000000)⟩, ⟨137, true, (18073/50000)⟩, ⟨569, false, (122141/250000)⟩, ⟨134, true, (57579/125000)⟩, ⟨125, true, (219871/500000)⟩, ⟨234, true, (86801/250000)⟩, ⟨15, true, (453523/1000000)⟩, ⟨37, true, (414453/1000000)⟩, ⟨35, true, (69101/125000)⟩, ⟨357, true, (22437/125000)⟩, ⟨146, false, (40067/100000)⟩, ⟨356, true, (6857/40000)⟩, ⟨456, true, (65661/500000)⟩, ⟨127, true, (126871/500000)⟩, ⟨17, true, (267523/1000000)⟩, ⟨27, true, (7949/62500)⟩, ⟨26, true, (6473/62500)⟩, ⟨67, true, (10941/62500)⟩, ⟨56, true, (117493/500000)⟩, ⟨467, true, (27251/200000)⟩, ⟨379, false, (472649/1000000)⟩, ⟨247, true, (44131/200000)⟩, ⟨567, true, (104983/1000000)⟩, ⟨13, true, (4119/10000)⟩, ⟨123, true, (65037/200000)⟩, ⟨379, true, (159543/500000)⟩, ⟨256, true, (173007/1000000)⟩, ⟨139, true, (14543/100000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 31, 32, 35, 36, 39, 40, 41, 42, 44, 51, 57, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [60, 56, 16, 32, 38], ⟨136, true, (118823/1000000)⟩⟩, ⟨.polynomial 11, [15, 57, 60, 59, 26], ⟨356, true, (171871/1000000)⟩⟩, ⟨.polynomial 60, [68, 19, 67, 57, 17], ⟨245, true, (10869/50000)⟩⟩, ⟨.polynomial 12, [16, 58, 14, 65, 42], ⟨45, true, (239871/1000000)⟩⟩, ⟨.polynomial 79, [17, 54, 15, 63, 43], ⟨59, true, (1671/4000)⟩⟩, ⟨.polynomial 62, [3, 54, 64, 32, 12], ⟨357, true, (181843/1000000)⟩⟩, ⟨.polynomial 16, [11, 56, 74, 65, 48], ⟨139, true, (156673/1000000)⟩⟩, ⟨.polynomial 80, [6, 76, 65, 18, 13, 30, 53], ⟨167, true, (31527/200000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (31527/200000)⟩, ⟨139, true, (156673/1000000)⟩, ⟨357, true, (181843/1000000)⟩, ⟨59, true, (1671/4000)⟩, ⟨45, true, (239871/1000000)⟩, ⟨245, true, (10869/50000)⟩, ⟨356, true, (171871/1000000)⟩, ⟨136, true, (118823/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 81, [66, 3, 38, 31, 64, 77, 54], ⟨679, true, (139739/1000000)⟩⟩, ⟨.polynomial 64, [71, 28, 64, 21, 17, 78, 48], ⟨47, true, (218497/1000000)⟩⟩, ⟨.polynomial 18, [60, 20, 3, 7, 69, 76, 49], ⟨249, true, (444397/1000000)⟩⟩, ⟨.polynomial 24, [71, 32, 22, 13, 39, 42, 57], ⟨126, true, (234829/1000000)⟩⟩, ⟨.polynomial 26, [74, 0, 67, 14, 72, 77, 47], ⟨256, true, (183231/1000000)⟩⟩, ⟨.polynomial 65, [63, 15, 6, 0, 72, 1, 52], ⟨269, true, (116677/500000)⟩⟩, ⟨.polynomial 27, [87, 12, 79, 27, 35, 76, 54], ⟨46, true, (7621/62500)⟩⟩, ⟨.polynomial 66, [81, 13, 3, 77, 80, 75, 55], ⟨146, true, (115259/500000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (115259/500000)⟩, ⟨46, true, (7621/62500)⟩, ⟨269, true, (116677/500000)⟩, ⟨256, true, (183231/1000000)⟩, ⟨126, true, (234829/1000000)⟩, ⟨249, true, (444397/1000000)⟩, ⟨47, true, (218497/1000000)⟩, ⟨679, true, (139739/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 28, [81, 75, 2, 78, 5, 14, 56], ⟨469, true, (225423/1000000)⟩⟩, ⟨.polynomial 67, [14, 16, 34, 46, 82, 77, 52], ⟨256, true, (18457/100000)⟩⟩, ⟨.polynomial 82, [83, 24, 42, 47, 44, 17, 53], ⟨267, true, (72221/500000)⟩⟩, ⟨.polynomial 31, [32, 67, 30, 49, 47, 68, 58], ⟨79, true, (33433/125000)⟩⟩, ⟨.polynomial 32, [24, 5, 20], ⟨34, true, (82051/200000)⟩⟩, ⟨.polynomial 69, [25, 44, 19], ⟨35, true, (913/1600)⟩⟩, ⟨.polynomial 70, [26, 44, 80], ⟨37, true, (26989/62500)⟩⟩, ⟨.polynomial 83, [92, 3, 72], ⟨59, true, (56683/125000)⟩⟩]
def state23 : List Endpoint := [⟨59, true, (56683/125000)⟩, ⟨37, true, (26989/62500)⟩, ⟨35, true, (913/1600)⟩, ⟨34, true, (82051/200000)⟩, ⟨79, true, (33433/125000)⟩, ⟨267, true, (72221/500000)⟩, ⟨256, true, (18457/100000)⟩, ⟨469, true, (225423/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 35, [26, 89, 24], ⟨234, true, (177889/500000)⟩⟩, ⟨.polynomial 84, [27, 6, 83], ⟨237, true, (375669/1000000)⟩⟩, ⟨.polynomial 71, [26, 25, 10], ⟨134, true, (118473/250000)⟩⟩, ⟨.polynomial 39, [27, 83, 10], ⟨349, true, (221487/500000)⟩⟩, ⟨.polynomial 85, [26, 66, 84], ⟨569, false, (244059/500000)⟩⟩, ⟨.polynomial 41, [28, 87, 21], ⟨137, true, (184729/500000)⟩⟩, ⟨.polynomial 42, [88, 86, 21], ⟨379, true, (325739/1000000)⟩⟩, ⟨.polynomial 43, [58, 80, 22], ⟨569, true, (168861/500000)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (168861/500000)⟩, ⟨379, true, (325739/1000000)⟩, ⟨137, true, (184729/500000)⟩, ⟨569, false, (244059/500000)⟩, ⟨349, true, (221487/500000)⟩, ⟨134, true, (118473/250000)⟩, ⟨237, true, (375669/1000000)⟩, ⟨234, true, (177889/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [7], ⟨123, true, (177889/500000)⟩⟩, ⟨.polynomial 45, [44], ⟨13, true, (453523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 34, 19, 38, 103, 28, 88], ⟨567, true, (106109/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [79, 86, 54, 104, 108, 32, 101], ⟨247, true, (226633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [80, 87, 55, 105, 57, 18, 24], ⟨267, true, (154897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [81, 88, 56, 106, 16, 99, 10], ⟨347, true, (42657/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [82, 89, 57, 107, 4, 77], ⟨137, false, (141393/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [83, 90, 58, 108, 44, 77, 32], ⟨379, false, (459821/1000000)⟩⟩]
def state25 : List Endpoint := [⟨379, false, (459821/1000000)⟩, ⟨137, false, (141393/250000)⟩, ⟨347, true, (42657/200000)⟩, ⟨267, true, (154897/1000000)⟩, ⟨247, true, (226633/1000000)⟩, ⟨567, true, (106109/1000000)⟩, ⟨13, true, (453523/1000000)⟩, ⟨123, true, (177889/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨379, false, (459821/1000000)⟩, ⟨137, false, (141393/250000)⟩, ⟨347, true, (42657/200000)⟩, ⟨267, true, (154897/1000000)⟩, ⟨247, true, (226633/1000000)⟩, ⟨567, true, (106109/1000000)⟩, ⟨13, true, (453523/1000000)⟩, ⟨123, true, (177889/500000)⟩, ⟨569, true, (168861/500000)⟩, ⟨379, true, (325739/1000000)⟩, ⟨137, true, (184729/500000)⟩, ⟨569, false, (244059/500000)⟩, ⟨349, true, (221487/500000)⟩, ⟨237, true, (375669/1000000)⟩, ⟨59, true, (56683/125000)⟩, ⟨37, true, (26989/62500)⟩, ⟨35, true, (913/1600)⟩, ⟨256, true, (18457/100000)⟩, ⟨469, true, (225423/1000000)⟩, ⟨146, true, (115259/500000)⟩, ⟨46, true, (7621/62500)⟩, ⟨47, true, (218497/1000000)⟩, ⟨679, true, (139739/1000000)⟩, ⟨139, true, (156673/1000000)⟩, ⟨357, true, (181843/1000000)⟩, ⟨45, true, (239871/1000000)⟩, ⟨356, true, (171871/1000000)⟩, ⟨136, true, (118823/1000000)⟩, ⟨346, true, (124551/1000000)⟩, ⟨358, true, (2247/20000)⟩, ⟨236, true, (138227/1000000)⟩, ⟨239, true, (33651/100000)⟩, ⟨39, true, (417861/1000000)⟩, ⟨125, true, (219871/500000)⟩, ⟨15, true, (453523/1000000)⟩, ⟨456, true, (65661/500000)⟩, ⟨127, true, (126871/500000)⟩, ⟨17, true, (267523/1000000)⟩, ⟨27, true, (7949/62500)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 22, 23, 24, 25, 30, 31, 33, 34, 36, 38, 39, 40, 41, 42, 43, 45, 49, 51, 57, 58, 59, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 57, 37, 75, 20, 35, 19], ⟨467, true, (1763/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [48, 29, 72, 31, 79, 17, 26], ⟨56, true, (24347/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 30, 73, 32, 40, 17, 23], ⟨67, true, (37847/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [50, 31, 74, 33, 39, 13, 61], ⟨167, true, (16229/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 23, 31, 32, 84, 83, 81], ⟨26, true, (13019/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [49, 13, 67, 31, 71, 28], ⟨136, true, (4859/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [50, 61, 15, 30, 86, 84, 82], ⟨27, true, (127897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 62, 16, 31, 13, 41, 81], ⟨17, true, (293487/1000000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (293487/1000000)⟩, ⟨27, true, (127897/1000000)⟩, ⟨136, true, (4859/40000)⟩, ⟨26, true, (13019/125000)⟩, ⟨167, true, (16229/100000)⟩, ⟨67, true, (37847/200000)⟩, ⟨56, true, (24347/100000)⟩, ⟨467, true, (1763/12500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [52, 63, 17, 32, 15, 41, 77], ⟨127, true, (137727/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [10, 5, 73, 3, 77, 70, 69], ⟨456, true, (66169/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [10, 32, 72, 74, 25, 42], ⟨36, true, (171851/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [11, 33, 73, 75, 24, 42], ⟨236, true, (3601/25000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [12, 34, 74, 76, 14, 24], ⟨346, true, (13273/100000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [13, 35, 75, 77, 37, 78], ⟨356, true, (177141/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [25, 36, 69, 19, 0, 79], ⟨357, true, (92307/500000)⟩⟩, ⟨.polynomial 72, [4, 13, 1], ⟨35, true, (296231/500000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (296231/500000)⟩, ⟨357, true, (92307/500000)⟩, ⟨356, true, (177141/1000000)⟩, ⟨346, true, (13273/100000)⟩, ⟨236, true, (3601/25000)⟩, ⟨36, true, (171851/1000000)⟩, ⟨456, true, (66169/500000)⟩, ⟨127, true, (137727/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 48, [5, 13, 80], ⟨37, true, (227043/500000)⟩⟩, ⟨.polynomial 0, [92, 9, 74], ⟨15, true, (479487/1000000)⟩⟩, ⟨.polynomial 73, [6, 35, 4], ⟨235, true, (505751/1000000)⟩⟩, ⟨.polynomial 74, [7, 22, 83], ⟨237, true, (391937/1000000)⟩⟩, ⟨.polynomial 52, [90, 11, 77], ⟨125, true, (230727/500000)⟩⟩, ⟨.polynomial 75, [8, 15, 40], ⟨134, true, (484723/1000000)⟩⟩, ⟨.polynomial 53, [9, 84, 40], ⟨349, true, (451153/1000000)⟩⟩, ⟨.polynomial 54, [67, 9, 85], ⟨569, false, (15089/31250)⟩⟩]
def state28 : List Endpoint := [⟨569, false, (15089/31250)⟩, ⟨349, true, (451153/1000000)⟩, ⟨134, true, (484723/1000000)⟩, ⟨125, true, (230727/500000)⟩, ⟨237, true, (391937/1000000)⟩, ⟨235, true, (505751/1000000)⟩, ⟨15, true, (479487/1000000)⟩, ⟨37, true, (227043/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨569, false, (15089/31250)⟩, ⟨349, true, (451153/1000000)⟩, ⟨134, true, (484723/1000000)⟩, ⟨125, true, (230727/500000)⟩, ⟨237, true, (391937/1000000)⟩, ⟨235, true, (505751/1000000)⟩, ⟨15, true, (479487/1000000)⟩, ⟨37, true, (227043/500000)⟩, ⟨35, true, (296231/500000)⟩, ⟨357, true, (92307/500000)⟩, ⟨356, true, (177141/1000000)⟩, ⟨456, true, (66169/500000)⟩, ⟨127, true, (137727/500000)⟩, ⟨17, true, (293487/1000000)⟩, ⟨27, true, (127897/1000000)⟩, ⟨136, true, (4859/40000)⟩, ⟨26, true, (13019/125000)⟩, ⟨167, true, (16229/100000)⟩, ⟨56, true, (24347/100000)⟩, ⟨467, true, (1763/12500)⟩, ⟨379, false, (459821/1000000)⟩, ⟨347, true, (42657/200000)⟩, ⟨247, true, (226633/1000000)⟩, ⟨567, true, (106109/1000000)⟩, ⟨13, true, (453523/1000000)⟩, ⟨123, true, (177889/500000)⟩, ⟨379, true, (325739/1000000)⟩, ⟨59, true, (56683/125000)⟩, ⟨256, true, (18457/100000)⟩, ⟨139, true, (156673/1000000)⟩, ⟨358, true, (2247/20000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 29, 30, 31, 33, 38, 41, 47, 53, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [15, 55, 17], ⟨137, true, (75353/200000)⟩⟩, ⟨.polynomial 56, [9, 30, 25, 57, 38], ⟨39, true, (464997/1000000)⟩⟩, ⟨.polynomial 76, [9, 55, 0, 57, 22], ⟨36, true, (92943/500000)⟩⟩, ⟨.polynomial 58, [28, 33, 66, 60, 41], ⟨138, true, (69399/500000)⟩⟩, ⟨.polynomial 77, [9, 33, 29, 60, 41], ⟨239, true, (46513/125000)⟩⟩, ⟨.polynomial 78, [9, 58, 0, 60, 25], ⟨236, true, (154529/1000000)⟩⟩, ⟨.polynomial 59, [65, 2, 64, 63, 39], ⟨358, true, (113293/1000000)⟩⟩, ⟨.polynomial 8, [28, 60, 8, 62, 27], ⟨346, true, (8399/62500)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (8399/62500)⟩, ⟨358, true, (113293/1000000)⟩, ⟨236, true, (154529/1000000)⟩, ⟨239, true, (46513/125000)⟩, ⟨138, true, (69399/500000)⟩, ⟨36, true, (92943/500000)⟩, ⟨39, true, (464997/1000000)⟩, ⟨137, true, (75353/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 10, [65, 61, 18, 37, 44], ⟨136, true, (122571/1000000)⟩⟩, ⟨.polynomial 11, [18, 62, 65, 64, 29], ⟨356, true, (177701/1000000)⟩⟩, ⟨.polynomial 12, [18, 62, 16, 69, 47], ⟨45, true, (32019/125000)⟩⟩, ⟨.polynomial 86, [16, 63, 14, 70, 48], ⟨245, true, (22601/100000)⟩⟩, ⟨.polynomial 87, [21, 59, 68, 60, 49], ⟨579, true, (11653/125000)⟩⟩, ⟨.polynomial 62, [3, 0, 69, 36, 13], ⟨357, true, (186819/1000000)⟩⟩, ⟨.polynomial 16, [12, 61, 78, 70, 54], ⟨139, true, (32663/200000)⟩⟩, ⟨.polynomial 80, [6, 80, 70, 21, 14, 33, 59], ⟨167, true, (168537/1000000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (168537/1000000)⟩, ⟨139, true, (32663/200000)⟩, ⟨357, true, (186819/1000000)⟩, ⟨579, true, (11653/125000)⟩, ⟨245, true, (22601/100000)⟩, ⟨45, true, (32019/125000)⟩, ⟨356, true, (177701/1000000)⟩, ⟨136, true, (122571/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 81, [71, 43, 42, 34, 69, 81, 60], ⟨679, true, (29693/200000)⟩⟩, ⟨.polynomial 64, [76, 30, 69, 24, 19, 82, 54], ⟨47, true, (14833/62500)⟩⟩, ⟨.polynomial 24, [75, 34, 24, 12, 42, 46, 62], ⟨126, true, (262503/1000000)⟩⟩, ⟨.polynomial 26, [78, 0, 71, 13, 76, 80, 52], ⟨256, true, (4857/25000)⟩⟩, ⟨.polynomial 27, [88, 10, 81, 28, 36, 79, 58], ⟨46, true, (64087/500000)⟩⟩, ⟨.polynomial 88, [10, 12, 32, 45, 0, 78, 54], ⟨56, true, (250163/1000000)⟩⟩, ⟨.polynomial 89, [1, 21, 41, 46, 4, 13, 55], ⟨67, true, (196041/1000000)⟩⟩, ⟨.polynomial 82, [84, 22, 42, 48, 45, 14, 56], ⟨267, true, (78361/500000)⟩⟩]
def state31 : List Endpoint := [⟨267, true, (78361/500000)⟩, ⟨67, true, (196041/1000000)⟩, ⟨56, true, (250163/1000000)⟩, ⟨46, true, (64087/500000)⟩, ⟨256, true, (4857/25000)⟩, ⟨126, true, (262503/1000000)⟩, ⟨47, true, (14833/62500)⟩, ⟨679, true, (29693/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 90, [81, 3, 30, 16, 48, 35, 68], ⟨146, true, (243477/1000000)⟩⟩, ⟨.polynomial 91, [81, 4, 52, 17, 23, 36, 69], ⟨469, true, (241219/1000000)⟩⟩, ⟨.polynomial 31, [34, 72, 32, 52, 50, 13, 63], ⟨79, true, (57859/200000)⟩⟩, ⟨.polynomial 32, [24, 6, 19], ⟨34, true, (112111/250000)⟩⟩, ⟨.polynomial 69, [25, 6, 18], ⟨35, true, (491/800)⟩⟩, ⟨.polynomial 70, [26, 6, 84], ⟨37, true, (474927/1000000)⟩⟩, ⟨.polynomial 35, [24, 91, 22], ⟨234, true, (381913/1000000)⟩⟩, ⟨.polynomial 84, [25, 7, 86], ⟨237, true, (404251/1000000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (404251/1000000)⟩, ⟨234, true, (381913/1000000)⟩, ⟨37, true, (474927/1000000)⟩, ⟨35, true, (491/800)⟩, ⟨34, true, (112111/250000)⟩, ⟨79, true, (57859/200000)⟩, ⟨469, true, (241219/1000000)⟩, ⟨146, true, (243477/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 71, [24, 23, 7], ⟨134, true, (31277/62500)⟩⟩, ⟨.polynomial 39, [25, 86, 7], ⟨349, true, (468603/1000000)⟩⟩, ⟨.polynomial 85, [24, 70, 87], ⟨569, false, (30143/62500)⟩⟩, ⟨.polynomial 41, [26, 90, 19], ⟨137, true, (96027/250000)⟩⟩, ⟨.polynomial 42, [91, 89, 19], ⟨379, true, (66893/200000)⟩⟩, ⟨.polynomial 43, [60, 24, 20], ⟨569, true, (173899/500000)⟩⟩, ⟨.polynomial 44, [7], ⟨123, true, (381913/1000000)⟩⟩, ⟨.polynomial 45, [45], ⟨13, true, (479487/1000000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (479487/1000000)⟩, ⟨123, true, (381913/1000000)⟩, ⟨569, true, (173899/500000)⟩, ⟨379, true, (66893/200000)⟩, ⟨137, true, (96027/250000)⟩, ⟨569, false, (30143/62500)⟩, ⟨349, true, (468603/1000000)⟩, ⟨134, true, (31277/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨13, true, (479487/1000000)⟩, ⟨123, true, (381913/1000000)⟩, ⟨569, true, (173899/500000)⟩, ⟨379, true, (66893/200000)⟩, ⟨137, true, (96027/250000)⟩, ⟨569, false, (30143/62500)⟩, ⟨349, true, (468603/1000000)⟩, ⟨134, true, (31277/62500)⟩, ⟨237, true, (404251/1000000)⟩, ⟨37, true, (474927/1000000)⟩, ⟨35, true, (491/800)⟩, ⟨34, true, (112111/250000)⟩, ⟨79, true, (57859/200000)⟩, ⟨469, true, (241219/1000000)⟩, ⟨146, true, (243477/1000000)⟩, ⟨46, true, (64087/500000)⟩, ⟨256, true, (4857/25000)⟩, ⟨126, true, (262503/1000000)⟩, ⟨47, true, (14833/62500)⟩, ⟨679, true, (29693/200000)⟩, ⟨139, true, (32663/200000)⟩, ⟨357, true, (186819/1000000)⟩, ⟨245, true, (22601/100000)⟩, ⟨45, true, (32019/125000)⟩, ⟨356, true, (177701/1000000)⟩, ⟨136, true, (122571/1000000)⟩, ⟨346, true, (8399/62500)⟩, ⟨358, true, (113293/1000000)⟩, ⟨236, true, (154529/1000000)⟩, ⟨239, true, (46513/125000)⟩, ⟨36, true, (92943/500000)⟩, ⟨39, true, (464997/1000000)⟩, ⟨125, true, (230727/500000)⟩, ⟨15, true, (479487/1000000)⟩, ⟨456, true, (66169/500000)⟩, ⟨127, true, (137727/500000)⟩, ⟨17, true, (293487/1000000)⟩, ⟨27, true, (127897/1000000)⟩, ⟨26, true, (13019/125000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 43, 46, 51, 52, 53, 54, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 26, 15, 30, 73, 21, 59], ⟨567, true, (3361/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 57, 37, 74, 77, 23, 71], ⟨247, true, (232701/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 58, 38, 75, 40, 18, 19], ⟨267, true, (166543/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [53, 59, 39, 76, 14, 70, 10], ⟨347, true, (111203/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [54, 60, 40, 77, 4, 49], ⟨137, false, (280957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [55, 61, 41, 78, 36, 49, 25], ⟨379, false, (452243/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 62, 42, 79, 21, 40, 20], ⟨467, true, (146273/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 33, 76, 35, 82, 17, 30], ⟨56, true, (127497/500000)⟩⟩]
def state34 : List Endpoint := [⟨56, true, (127497/500000)⟩, ⟨467, true, (146273/1000000)⟩, ⟨379, false, (452243/1000000)⟩, ⟨137, false, (280957/500000)⟩, ⟨347, true, (111203/500000)⟩, ⟨267, true, (166543/1000000)⟩, ⟨247, true, (232701/1000000)⟩, ⟨567, true, (3361/31250)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 34, 77, 36, 45, 17, 26], ⟨67, true, (202419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [56, 35, 78, 37, 44, 13, 66], ⟨167, true, (17117/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 24, 35, 36, 87, 86, 84], ⟨26, true, (13063/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [56, 67, 15, 32, 75, 66], ⟨579, true, (46729/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [56, 14, 73, 36, 77, 32], ⟨136, true, (24851/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [57, 1, 16, 34, 13, 46, 85], ⟨17, true, (977/3125)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [58, 2, 17, 35, 15, 46, 82], ⟨127, true, (7313/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [10, 5, 78, 2, 82, 75, 74], ⟨456, true, (33269/250000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (33269/250000)⟩, ⟨127, true, (7313/25000)⟩, ⟨17, true, (977/3125)⟩, ⟨136, true, (24851/200000)⟩, ⟨579, true, (46729/500000)⟩, ⟨26, true, (13063/125000)⟩, ⟨167, true, (17117/100000)⟩, ⟨67, true, (202419/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [10, 35, 77, 79, 25, 47], ⟨36, true, (193287/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [11, 36, 78, 80, 25, 46], ⟨236, true, (3193/20000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [12, 37, 79, 81, 14, 24], ⟨346, true, (1421/10000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [13, 38, 80, 82, 40, 83], ⟨356, true, (181133/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [25, 39, 8, 19, 0, 84], ⟨357, true, (23733/125000)⟩⟩, ⟨.polynomial 72, [4, 13, 1], ⟨35, true, (314707/500000)⟩⟩, ⟨.polynomial 48, [5, 13, 85], ⟨37, true, (244353/500000)⟩⟩, ⟨.polynomial 0, [96, 9, 79], ⟨15, true, (6233/12500)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (6233/12500)⟩, ⟨37, true, (244353/500000)⟩, ⟨35, true, (314707/500000)⟩, ⟨357, true, (23733/125000)⟩, ⟨356, true, (181133/1000000)⟩, ⟨346, true, (1421/10000)⟩, ⟨236, true, (3193/20000)⟩, ⟨36, true, (193287/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨15, true, (6233/12500)⟩, ⟨37, true, (244353/500000)⟩, ⟨35, true, (314707/500000)⟩, ⟨357, true, (23733/125000)⟩, ⟨356, true, (181133/1000000)⟩, ⟨346, true, (1421/10000)⟩, ⟨236, true, (3193/20000)⟩, ⟨456, true, (33269/250000)⟩, ⟨127, true, (7313/25000)⟩, ⟨17, true, (977/3125)⟩, ⟨136, true, (24851/200000)⟩, ⟨579, true, (46729/500000)⟩, ⟨26, true, (13063/125000)⟩, ⟨167, true, (17117/100000)⟩, ⟨56, true, (127497/500000)⟩, ⟨467, true, (146273/1000000)⟩, ⟨379, false, (452243/1000000)⟩, ⟨347, true, (111203/500000)⟩, ⟨267, true, (166543/1000000)⟩, ⟨247, true, (232701/1000000)⟩, ⟨567, true, (3361/31250)⟩, ⟨13, true, (479487/1000000)⟩, ⟨123, true, (381913/1000000)⟩, ⟨379, true, (66893/200000)⟩, ⟨79, true, (57859/200000)⟩, ⟨469, true, (241219/1000000)⟩, ⟨146, true, (243477/1000000)⟩, ⟨256, true, (4857/25000)⟩, ⟨139, true, (32663/200000)⟩, ⟨358, true, (113293/1000000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 36, 37, 38, 40, 44, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 92, [62, 24, 11], ⟨59, true, (475753/1000000)⟩⟩, ⟨.polynomial 73, [7, 28, 5], ⟨235, true, (535063/1000000)⟩⟩, ⟨.polynomial 74, [8, 20, 55], ⟨237, true, (419193/1000000)⟩⟩, ⟨.polynomial 75, [8, 13, 29], ⟨134, true, (63729/125000)⟩⟩, ⟨.polynomial 53, [9, 55, 29], ⟨349, true, (476319/1000000)⟩⟩, ⟨.polynomial 54, [40, 9, 56], ⟨569, false, (59857/125000)⟩⟩, ⟨.polynomial 55, [16, 59, 19], ⟨137, true, (15537/40000)⟩⟩, ⟨.polynomial 93, [50, 39, 28, 64, 62], ⟨34, false, (51579/62500)⟩⟩]
def state37 : List Endpoint := [⟨34, false, (51579/62500)⟩, ⟨137, true, (15537/40000)⟩, ⟨569, false, (59857/125000)⟩, ⟨349, true, (476319/1000000)⟩, ⟨134, true, (63729/125000)⟩, ⟨237, true, (419193/1000000)⟩, ⟨235, true, (535063/1000000)⟩, ⟨59, true, (475753/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 56, [10, 36, 29, 62, 44], ⟨39, true, (49693/100000)⟩⟩, ⟨.polynomial 76, [10, 60, 0, 62, 25], ⟨36, true, (202687/1000000)⟩⟩, ⟨.polynomial 58, [32, 39, 70, 65, 47], ⟨138, true, (17897/125000)⟩⟩, ⟨.polynomial 77, [9, 39, 33, 65, 47], ⟨239, true, (100523/250000)⟩⟩, ⟨.polynomial 78, [9, 63, 0, 65, 28], ⟨236, true, (16889/100000)⟩⟩, ⟨.polynomial 59, [70, 2, 69, 68, 45], ⟨358, true, (114043/1000000)⟩⟩, ⟨.polynomial 8, [31, 65, 9, 67, 30], ⟨346, true, (71843/500000)⟩⟩, ⟨.polynomial 10, [70, 66, 19, 43, 50], ⟨136, true, (1/8)⟩⟩]
def state38 : List Endpoint := [⟨136, true, (1/8)⟩, ⟨346, true, (71843/500000)⟩, ⟨358, true, (114043/1000000)⟩, ⟨236, true, (16889/100000)⟩, ⟨239, true, (100523/250000)⟩, ⟨138, true, (17897/125000)⟩, ⟨36, true, (202687/1000000)⟩, ⟨39, true, (49693/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 11, [19, 67, 70, 69, 32], ⟨356, true, (181759/1000000)⟩⟩, ⟨.polynomial 94, [81, 20, 79, 15, 60], ⟨257, true, (11799/125000)⟩⟩, ⟨.polynomial 12, [20, 68, 18, 75, 54], ⟨45, true, (270613/1000000)⟩⟩, ⟨.polynomial 87, [22, 64, 73, 65, 55], ⟨579, true, (93781/1000000)⟩⟩, ⟨.polynomial 62, [3, 0, 74, 40, 14], ⟨357, true, (19147/100000)⟩⟩, ⟨.polynomial 95, [42, 65, 82, 14, 54], ⟨139, true, (17029/100000)⟩⟩, ⟨.polynomial 80, [6, 84, 75, 22, 15, 36, 65], ⟨167, true, (179173/1000000)⟩⟩, ⟨.polynomial 81, [76, 22, 46, 37, 74, 85, 66], ⟨679, true, (157651/1000000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (157651/1000000)⟩, ⟨167, true, (179173/1000000)⟩, ⟨139, true, (17029/100000)⟩, ⟨357, true, (19147/100000)⟩, ⟨579, true, (93781/1000000)⟩, ⟨45, true, (270613/1000000)⟩, ⟨257, true, (11799/125000)⟩, ⟨356, true, (181759/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 64, [81, 33, 74, 25, 20, 86, 60], ⟨47, true, (253711/1000000)⟩⟩, ⟨.polynomial 24, [80, 37, 25, 12, 46, 52, 68], ⟨126, true, (71277/250000)⟩⟩, ⟨.polynomial 26, [83, 0, 76, 13, 81, 85, 58], ⟨256, true, (203709/1000000)⟩⟩, ⟨.polynomial 27, [92, 10, 86, 29, 39, 84, 64], ⟨46, true, (133661/1000000)⟩⟩, ⟨.polynomial 88, [9, 12, 35, 49, 0, 83, 60], ⟨56, true, (264071/1000000)⟩⟩, ⟨.polynomial 89, [1, 22, 44, 50, 4, 13, 61], ⟨67, true, (213269/1000000)⟩⟩, ⟨.polynomial 82, [89, 23, 45, 52, 49, 14, 62], ⟨267, true, (83963/500000)⟩⟩, ⟨.polynomial 90, [86, 3, 31, 16, 52, 38, 74], ⟨146, true, (130187/500000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (130187/500000)⟩, ⟨267, true, (83963/500000)⟩, ⟨67, true, (213269/1000000)⟩, ⟨56, true, (264071/1000000)⟩, ⟨46, true, (133661/1000000)⟩, ⟨256, true, (203709/1000000)⟩, ⟨126, true, (71277/250000)⟩, ⟨47, true, (253711/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 91, [86, 4, 31, 17, 23, 39, 75], ⟨469, true, (25927/100000)⟩⟩, ⟨.polynomial 31, [35, 77, 33, 56, 54, 13, 69], ⟨79, true, (77091/250000)⟩⟩, ⟨.polynomial 32, [24, 6, 19], ⟨34, true, (240017/500000)⟩⟩, ⟨.polynomial 69, [25, 6, 18], ⟨35, true, (648517/1000000)⟩⟩, ⟨.polynomial 70, [26, 6, 89], ⟨37, true, (127239/250000)⟩⟩, ⟨.polynomial 83, [99, 3, 17], ⟨59, true, (99029/200000)⟩⟩, ⟨.polynomial 35, [25, 97, 23], ⟨234, true, (50697/125000)⟩⟩, ⟨.polynomial 84, [26, 8, 92], ⟨237, true, (53727/125000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (53727/125000)⟩, ⟨234, true, (50697/125000)⟩, ⟨59, true, (99029/200000)⟩, ⟨37, true, (127239/250000)⟩, ⟨35, true, (648517/1000000)⟩, ⟨34, true, (240017/500000)⟩, ⟨79, true, (77091/250000)⟩, ⟨469, true, (25927/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨237, true, (53727/125000)⟩, ⟨234, true, (50697/125000)⟩, ⟨59, true, (99029/200000)⟩, ⟨37, true, (127239/250000)⟩, ⟨35, true, (648517/1000000)⟩, ⟨34, true, (240017/500000)⟩, ⟨79, true, (77091/250000)⟩, ⟨469, true, (25927/100000)⟩, ⟨146, true, (130187/500000)⟩, ⟨46, true, (133661/1000000)⟩, ⟨256, true, (203709/1000000)⟩, ⟨126, true, (71277/250000)⟩, ⟨679, true, (157651/1000000)⟩, ⟨167, true, (179173/1000000)⟩, ⟨139, true, (17029/100000)⟩, ⟨357, true, (19147/100000)⟩, ⟨579, true, (93781/1000000)⟩, ⟨45, true, (270613/1000000)⟩, ⟨257, true, (11799/125000)⟩, ⟨356, true, (181759/1000000)⟩, ⟨136, true, (1/8)⟩, ⟨346, true, (71843/500000)⟩, ⟨358, true, (114043/1000000)⟩, ⟨236, true, (16889/100000)⟩, ⟨239, true, (100523/250000)⟩, ⟨36, true, (202687/1000000)⟩, ⟨39, true, (49693/100000)⟩, ⟨34, false, (51579/62500)⟩, ⟨15, true, (6233/12500)⟩, ⟨456, true, (33269/250000)⟩, ⟨127, true, (7313/25000)⟩, ⟨17, true, (977/3125)⟩, ⟨26, true, (13063/125000)⟩, ⟨567, true, (3361/31250)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 40, 47, 48, 49, 52, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 37, [18, 30, 50], ⟨125, true, (59989/125000)⟩⟩, ⟨.polynomial 71, [22, 21, 9], ⟨134, true, (26453/50000)⟩⟩, ⟨.polynomial 39, [23, 57, 9], ⟨349, true, (123989/250000)⟩⟩, ⟨.polynomial 85, [22, 42, 58], ⟨569, false, (47823/100000)⟩⟩, ⟨.polynomial 41, [24, 61, 17], ⟨137, true, (397173/1000000)⟩⟩, ⟨.polynomial 42, [62, 60, 17], ⟨379, true, (343651/1000000)⟩⟩, ⟨.polynomial 43, [39, 22, 18], ⟨569, true, (44873/125000)⟩⟩, ⟨.polynomial 44, [8], ⟨123, true, (50697/125000)⟩⟩]
def state42 : List Endpoint := [⟨123, true, (50697/125000)⟩, ⟨569, true, (44873/125000)⟩, ⟨379, true, (343651/1000000)⟩, ⟨137, true, (397173/1000000)⟩, ⟨569, false, (47823/100000)⟩, ⟨349, true, (123989/250000)⟩, ⟨134, true, (26453/50000)⟩, ⟨125, true, (59989/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [36], ⟨13, true, (6233/12500)⟩⟩, ⟨.polynomial 46, [7], ⟨145, false, (23547/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [37, 31, 19, 35, 38, 69, 64], ⟨156, true, (76891/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [38, 32, 20, 36, 77, 26, 64], ⟨567, true, (27237/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [39, 33, 21, 37, 43, 7, 63], ⟨167, true, (36101/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [58, 63, 44, 79, 45, 23, 24], ⟨267, true, (176947/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [59, 64, 45, 80, 19, 75, 12], ⟨347, true, (230891/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [60, 65, 46, 81, 6, 55], ⟨137, false, (111843/200000)⟩⟩]
def state43 : List Endpoint := [⟨137, false, (111843/200000)⟩, ⟨347, true, (230891/1000000)⟩, ⟨267, true, (176947/1000000)⟩, ⟨167, true, (36101/200000)⟩, ⟨567, true, (27237/250000)⟩, ⟨156, true, (76891/200000)⟩, ⟨145, false, (23547/50000)⟩, ⟨13, true, (6233/12500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [61, 66, 47, 82, 42, 55, 30], ⟨379, false, (446761/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 67, 48, 83, 26, 46, 25], ⟨467, true, (18887/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 39, 81, 41, 86, 22, 35], ⟨56, true, (66347/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [55, 27, 39, 40, 89, 88, 86], ⟨26, true, (26183/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [60, 70, 15, 35, 78, 69], ⟨579, true, (1468/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [60, 14, 76, 40, 80, 35], ⟨136, true, (126819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [61, 1, 16, 37, 13, 50, 87], ⟨17, true, (328739/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [62, 2, 17, 38, 15, 22, 85], ⟨127, true, (15429/50000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (15429/50000)⟩, ⟨17, true, (328739/1000000)⟩, ⟨136, true, (126819/1000000)⟩, ⟨579, true, (1468/15625)⟩, ⟨26, true, (26183/250000)⟩, ⟨56, true, (66347/250000)⟩, ⟨467, true, (18887/125000)⟩, ⟨379, false, (446761/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [8, 11, 81, 2, 85, 78, 77], ⟨456, true, (133779/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [8, 37, 80, 82, 28, 51], ⟨36, true, (20939/100000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,5, false⟩, [9, 38, 81, 83, 73, 92, 28], ⟨56, false, (389153/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [10, 39, 82, 84, 27, 51], ⟨236, true, (86587/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [11, 40, 83, 85, 13, 25], ⟨346, true, (18913/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [12, 41, 84, 86, 44, 87], ⟨356, true, (184323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 80, 81, 83, 35, 34, 21], ⟨37, true, (516979/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [27, 43, 10, 19, 1, 89], ⟨357, true, (38863/200000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (38863/200000)⟩, ⟨37, true, (516979/1000000)⟩, ⟨356, true, (184323/1000000)⟩, ⟨346, true, (18913/125000)⟩, ⟨236, true, (86587/500000)⟩, ⟨56, false, (389153/1000000)⟩, ⟨36, true, (20939/100000)⟩, ⟨456, true, (133779/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨357, true, (38863/200000)⟩, ⟨37, true, (516979/1000000)⟩, ⟨356, true, (184323/1000000)⟩, ⟨346, true, (18913/125000)⟩, ⟨236, true, (86587/500000)⟩, ⟨56, false, (389153/1000000)⟩, ⟨36, true, (20939/100000)⟩, ⟨456, true, (133779/1000000)⟩, ⟨127, true, (15429/50000)⟩, ⟨17, true, (328739/1000000)⟩, ⟨136, true, (126819/1000000)⟩, ⟨579, true, (1468/15625)⟩, ⟨26, true, (26183/250000)⟩, ⟨56, true, (66347/250000)⟩, ⟨467, true, (18887/125000)⟩, ⟨379, false, (446761/1000000)⟩, ⟨137, false, (111843/200000)⟩, ⟨347, true, (230891/1000000)⟩, ⟨267, true, (176947/1000000)⟩, ⟨167, true, (36101/200000)⟩, ⟨567, true, (27237/250000)⟩, ⟨156, true, (76891/200000)⟩, ⟨13, true, (6233/12500)⟩, ⟨123, true, (50697/125000)⟩, ⟨379, true, (343651/1000000)⟩, ⟨79, true, (77091/250000)⟩, ⟨469, true, (25927/100000)⟩, ⟨146, true, (130187/500000)⟩, ⟨256, true, (203709/1000000)⟩, ⟨139, true, (17029/100000)⟩, ⟨358, true, (114043/1000000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 38, 39, 40, 42, 46, 54, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 72, [6, 13, 2], ⟨35, true, (659101/1000000)⟩⟩, ⟨.polynomial 0, [62, 10, 47], ⟨15, true, (514739/1000000)⟩⟩, ⟨.polynomial 92, [63, 27, 13], ⟨59, true, (123829/250000)⟩⟩, ⟨.polynomial 73, [7, 31, 5], ⟨235, true, (280603/500000)⟩⟩, ⟨.polynomial 74, [8, 22, 57], ⟨237, true, (443121/1000000)⟩⟩, ⟨.polynomial 75, [8, 15, 32], ⟨134, true, (538497/1000000)⟩⟩, ⟨.polynomial 53, [9, 57, 32], ⟨349, true, (251787/500000)⟩⟩, ⟨.polynomial 96, [9, 17, 28], ⟨135, true, (695597/1000000)⟩⟩]
def state46 : List Endpoint := [⟨135, true, (695597/1000000)⟩, ⟨349, true, (251787/500000)⟩, ⟨134, true, (538497/1000000)⟩, ⟨237, true, (443121/1000000)⟩, ⟨235, true, (280603/500000)⟩, ⟨59, true, (123829/250000)⟩, ⟨15, true, (514739/1000000)⟩, ⟨35, true, (659101/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 54, [44, 10, 59], ⟨569, false, (237833/500000)⟩⟩, ⟨.polynomial 55, [19, 62, 28], ⟨137, true, (100081/250000)⟩⟩, ⟨.polynomial 93, [53, 43, 32, 66, 2], ⟨34, false, (12812/15625)⟩⟩, ⟨.polynomial 56, [10, 40, 33, 65, 48], ⟨39, true, (65359/125000)⟩⟩, ⟨.polynomial 76, [13, 63, 0, 65, 27], ⟨36, true, (10823/50000)⟩⟩, ⟨.polynomial 58, [36, 43, 72, 5, 51], ⟨138, true, (147337/1000000)⟩⟩, ⟨.polynomial 77, [10, 43, 37, 68, 51], ⟨239, true, (86033/200000)⟩⟩, ⟨.polynomial 78, [10, 66, 0, 68, 30], ⟨236, true, (181787/1000000)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (181787/1000000)⟩, ⟨239, true, (86033/200000)⟩, ⟨138, true, (147337/1000000)⟩, ⟨36, true, (10823/50000)⟩, ⟨39, true, (65359/125000)⟩, ⟨34, false, (12812/15625)⟩, ⟨137, true, (100081/250000)⟩, ⟨569, false, (237833/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 59, [72, 2, 71, 8, 49], ⟨358, true, (114961/1000000)⟩⟩, ⟨.polynomial 8, [34, 68, 10, 70, 32], ⟨346, true, (152889/1000000)⟩⟩, ⟨.polynomial 10, [10, 69, 20, 47, 54], ⟨136, true, (31899/250000)⟩⟩, ⟨.polynomial 11, [19, 70, 73, 72, 34], ⟨356, true, (46229/250000)⟩⟩, ⟨.polynomial 94, [83, 20, 81, 16, 63], ⟨257, true, (1532/15625)⟩⟩, ⟨.polynomial 12, [20, 71, 19, 77, 58], ⟨45, true, (70583/250000)⟩⟩, ⟨.polynomial 87, [22, 67, 76, 68, 59], ⟨579, true, (47127/500000)⟩⟩, ⟨.polynomial 62, [3, 0, 77, 43, 14], ⟨357, true, (195597/1000000)⟩⟩]
def state48 : List Endpoint := [⟨357, true, (195597/1000000)⟩, ⟨579, true, (47127/500000)⟩, ⟨45, true, (70583/250000)⟩, ⟨257, true, (1532/15625)⟩, ⟨356, true, (46229/250000)⟩, ⟨136, true, (31899/250000)⟩, ⟨346, true, (152889/1000000)⟩, ⟨358, true, (114961/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 95, [46, 68, 84, 14, 58], ⟨139, true, (88191/500000)⟩⟩, ⟨.polynomial 97, [19, 69, 0, 72, 41], ⟨149, true, (118887/1000000)⟩⟩, ⟨.polynomial 80, [7, 87, 79, 24, 16, 39, 69], ⟨167, true, (94683/500000)⟩⟩, ⟨.polynomial 81, [80, 24, 51, 40, 78, 88, 70], ⟨679, true, (83237/500000)⟩⟩, ⟨.polynomial 64, [84, 37, 78, 29, 22, 89, 65], ⟨47, true, (13401/50000)⟩⟩, ⟨.polynomial 24, [21, 41, 27, 13, 51, 57, 72], ⟨126, true, (61153/200000)⟩⟩, ⟨.polynomial 26, [86, 0, 80, 14, 22, 88, 63], ⟨256, true, (42489/200000)⟩⟩, ⟨.polynomial 98, [87, 39, 81, 26, 25, 10, 68], ⟨247, true, (244771/1000000)⟩⟩]
def state49 : List Endpoint := [⟨247, true, (244771/1000000)⟩, ⟨256, true, (42489/200000)⟩, ⟨126, true, (61153/200000)⟩, ⟨47, true, (13401/50000)⟩, ⟨679, true, (83237/500000)⟩, ⟨167, true, (94683/500000)⟩, ⟨149, true, (118887/1000000)⟩, ⟨139, true, (88191/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [96, 12, 90, 31, 44, 88, 70], ⟨46, true, (138039/1000000)⟩⟩, ⟨.polynomial 88, [11, 14, 40, 55, 0, 25, 66], ⟨56, true, (13783/50000)⟩⟩, ⟨.polynomial 89, [1, 24, 48, 56, 5, 15, 67], ⟨67, true, (57143/250000)⟩⟩, ⟨.polynomial 82, [93, 25, 49, 58, 3, 16, 68], ⟨267, true, (44987/250000)⟩⟩, ⟨.polynomial 99, [34, 87, 81, 23, 96, 16, 75], ⟨136, true, (12909/100000)⟩⟩, ⟨.polynomial 90, [29, 4, 35, 19, 59, 44, 80], ⟨146, true, (275443/1000000)⟩⟩, ⟨.polynomial 91, [92, 5, 35, 20, 26, 45, 81], ⟨469, true, (137751/500000)⟩⟩, ⟨.polynomial 100, [104, 60, 61, 8, 101, 19, 44], ⟨123, true, (102071/250000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (102071/250000)⟩, ⟨469, true, (137751/500000)⟩, ⟨146, true, (275443/1000000)⟩, ⟨136, true, (12909/100000)⟩, ⟨267, true, (44987/250000)⟩, ⟨67, true, (57143/250000)⟩, ⟨56, true, (13783/50000)⟩, ⟨46, true, (138039/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨123, true, (102071/250000)⟩, ⟨469, true, (137751/500000)⟩, ⟨146, true, (275443/1000000)⟩, ⟨136, true, (12909/100000)⟩, ⟨267, true, (44987/250000)⟩, ⟨67, true, (57143/250000)⟩, ⟨56, true, (13783/50000)⟩, ⟨46, true, (138039/1000000)⟩, ⟨256, true, (42489/200000)⟩, ⟨126, true, (61153/200000)⟩, ⟨679, true, (83237/500000)⟩, ⟨167, true, (94683/500000)⟩, ⟨149, true, (118887/1000000)⟩, ⟨139, true, (88191/500000)⟩, ⟨357, true, (195597/1000000)⟩, ⟨579, true, (47127/500000)⟩, ⟨356, true, (46229/250000)⟩, ⟨346, true, (152889/1000000)⟩, ⟨358, true, (114961/1000000)⟩, ⟨236, true, (181787/1000000)⟩, ⟨239, true, (86033/200000)⟩, ⟨36, true, (10823/50000)⟩, ⟨39, true, (65359/125000)⟩, ⟨34, false, (12812/15625)⟩, ⟨15, true, (514739/1000000)⟩, ⟨35, true, (659101/1000000)⟩, ⟨456, true, (133779/1000000)⟩, ⟨127, true, (15429/50000)⟩, ⟨17, true, (328739/1000000)⟩, ⟨26, true, (26183/250000)⟩, ⟨567, true, (27237/250000)⟩, ⟨156, true, (76891/200000)⟩, ⟨13, true, (6233/12500)⟩, ⟨379, true, (343651/1000000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 27, 28, 29, 38, 39, 47, 48, 49, 52, 60, 61, 62, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 101, [68, 49, 0, 64, 65, 14, 45], ⟨257, true, (49099/500000)⟩⟩, ⟨.polynomial 31, [26, 48, 25, 34, 33, 16, 41], ⟨79, true, (325371/1000000)⟩⟩, ⟨.polynomial 32, [23, 9, 19], ⟨34, true, (126847/250000)⟩⟩, ⟨.polynomial 70, [24, 8, 59], ⟨37, true, (33627/62500)⟩⟩, ⟨.polynomial 83, [68, 2, 19], ⟨59, true, (4101/8000)⟩⟩, ⟨.polynomial 35, [24, 66, 22], ⟨234, true, (106919/250000)⟩⟩, ⟨.polynomial 84, [25, 10, 62], ⟨237, true, (90947/200000)⟩⟩, ⟨.polynomial 37, [6, 34, 56], ⟨125, true, (249889/500000)⟩⟩]
def state51 : List Endpoint := [⟨125, true, (249889/500000)⟩, ⟨237, true, (90947/200000)⟩, ⟨234, true, (106919/250000)⟩, ⟨59, true, (4101/8000)⟩, ⟨37, true, (33627/62500)⟩, ⟨34, true, (126847/250000)⟩, ⟨79, true, (325371/1000000)⟩, ⟨257, true, (49099/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 71, [25, 11, 10], ⟨134, true, (278711/500000)⟩⟩, ⟨.polynomial 39, [26, 63, 10], ⟨349, true, (521391/1000000)⟩⟩, ⟨.polynomial 102, [26, 13, 41], ⟨135, true, (698461/1000000)⟩⟩, ⟨.polynomial 85, [27, 50, 65], ⟨569, false, (475073/1000000)⟩⟩, ⟨.polynomial 41, [15, 68, 23], ⟨137, true, (6429/15625)⟩⟩, ⟨.polynomial 42, [69, 67, 23], ⟨379, true, (176237/500000)⟩⟩, ⟨.polynomial 43, [44, 29, 24], ⟨569, true, (92419/250000)⟩⟩, ⟨.polynomial 44, [9], ⟨123, true, (106919/250000)⟩⟩]
def state52 : List Endpoint := [⟨123, true, (106919/250000)⟩, ⟨569, true, (92419/250000)⟩, ⟨379, true, (176237/500000)⟩, ⟨137, true, (6429/15625)⟩, ⟨569, false, (475073/1000000)⟩, ⟨135, true, (698461/1000000)⟩, ⟨349, true, (521391/1000000)⟩, ⟨134, true, (278711/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 45, [40], ⟨13, true, (514739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [40, 34, 24, 38, 41, 6, 70], ⟨156, true, (39357/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [41, 35, 25, 39, 82, 32, 70], ⟨567, true, (110271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [42, 36, 26, 40, 47, 6, 69], ⟨167, true, (95283/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 69, 48, 84, 49, 28, 29], ⟨267, true, (186711/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 70, 49, 85, 18, 80, 12], ⟨347, true, (119371/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [66, 71, 50, 86, 5, 62], ⟨137, false, (278473/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [67, 72, 51, 87, 45, 62, 36], ⟨379, false, (442247/1000000)⟩⟩]
def state53 : List Endpoint := [⟨379, false, (442247/1000000)⟩, ⟨137, false, (278473/500000)⟩, ⟨347, true, (119371/500000)⟩, ⟨267, true, (186711/1000000)⟩, ⟨167, true, (95283/500000)⟩, ⟨567, true, (110271/1000000)⟩, ⟨156, true, (39357/100000)⟩, ⟨13, true, (514739/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [66, 39, 22, 88, 31, 50, 25], ⟨467, true, (154357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,3, true⟩, [66, 41, 33, 44, 93, 71], ⟨36, false, (391119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [62, 28, 29, 43, 94, 93, 91], ⟨26, true, (21023/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [67, 76, 14, 41, 84, 75], ⟨579, true, (9439/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [67, 13, 82, 44, 17, 41], ⟨136, true, (6479/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [68, 1, 15, 43, 12, 53, 92], ⟨17, true, (171641/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [69, 2, 16, 44, 14, 22, 90], ⟨127, true, (65073/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,1, false⟩, [8, 11, 87, 2, 76, 68], ⟨16, false, (506509/1000000)⟩⟩]
def state54 : List Endpoint := [⟨16, false, (506509/1000000)⟩, ⟨127, true, (65073/200000)⟩, ⟨17, true, (171641/500000)⟩, ⟨136, true, (6479/50000)⟩, ⟨579, true, (9439/100000)⟩, ⟨26, true, (21023/200000)⟩, ⟨36, false, (391119/1000000)⟩, ⟨467, true, (154357/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [9, 12, 88, 3, 91, 85, 84], ⟨456, true, (4203/31250)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [9, 43, 87, 89, 29, 55], ⟨36, true, (223097/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,5, false⟩, [10, 44, 88, 90, 80, 98, 29], ⟨56, false, (190251/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [11, 45, 89, 91, 28, 55], ⟨236, true, (37217/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [12, 46, 90, 92, 14, 26], ⟨346, true, (19981/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [13, 47, 91, 93, 51, 94], ⟨356, true, (187073/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [14, 48, 92, 94, 74, 88, 50], ⟨146, false, (74641/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [27, 49, 11, 20, 1, 96], ⟨357, true, (39651/200000)⟩⟩]
def state55 : List Endpoint := [⟨357, true, (39651/200000)⟩, ⟨146, false, (74641/200000)⟩, ⟨356, true, (187073/1000000)⟩, ⟨346, true, (19981/125000)⟩, ⟨236, true, (37217/200000)⟩, ⟨56, false, (190251/500000)⟩, ⟨36, true, (223097/1000000)⟩, ⟨456, true, (4203/31250)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨357, true, (39651/200000)⟩, ⟨146, false, (74641/200000)⟩, ⟨356, true, (187073/1000000)⟩, ⟨346, true, (19981/125000)⟩, ⟨236, true, (37217/200000)⟩, ⟨56, false, (190251/500000)⟩, ⟨36, true, (223097/1000000)⟩, ⟨456, true, (4203/31250)⟩, ⟨16, false, (506509/1000000)⟩, ⟨127, true, (65073/200000)⟩, ⟨17, true, (171641/500000)⟩, ⟨136, true, (6479/50000)⟩, ⟨579, true, (9439/100000)⟩, ⟨26, true, (21023/200000)⟩, ⟨36, false, (391119/1000000)⟩, ⟨467, true, (154357/1000000)⟩, ⟨379, false, (442247/1000000)⟩, ⟨137, false, (278473/500000)⟩, ⟨347, true, (119371/500000)⟩, ⟨267, true, (186711/1000000)⟩, ⟨167, true, (95283/500000)⟩, ⟨567, true, (110271/1000000)⟩, ⟨156, true, (39357/100000)⟩, ⟨13, true, (514739/1000000)⟩, ⟨123, true, (106919/250000)⟩, ⟨379, true, (176237/500000)⟩, ⟨79, true, (325371/1000000)⟩, ⟨257, true, (49099/500000)⟩, ⟨469, true, (137751/500000)⟩, ⟨146, true, (275443/1000000)⟩, ⟨67, true, (57143/250000)⟩, ⟨56, true, (13783/50000)⟩, ⟨256, true, (42489/200000)⟩, ⟨679, true, (83237/500000)⟩, ⟨139, true, (88191/500000)⟩, ⟨358, true, (114961/1000000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 38, 39, 41, 42, 45, 46, 48, 50, 53, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 72, [6, 31, 2], ⟨35, true, (68583/100000)⟩⟩, ⟨.polynomial 48, [7, 31, 59], ⟨37, true, (544669/1000000)⟩⟩, ⟨.polynomial 0, [68, 12, 53], ⟨15, true, (264641/500000)⟩⟩, ⟨.polynomial 92, [69, 29, 15], ⟨59, true, (512761/1000000)⟩⟩, ⟨.polynomial 50, [8, 67, 7], ⟨234, true, (438933/1000000)⟩⟩, ⟨.polynomial 73, [9, 37, 7], ⟨235, true, (585603/1000000)⟩⟩, ⟨.polynomial 74, [10, 25, 64], ⟨237, true, (116449/250000)⟩⟩, ⟨.polynomial 52, [34, 16, 58], ⟨125, true, (516563/1000000)⟩⟩]
def state56 : List Endpoint := [⟨125, true, (516563/1000000)⟩, ⟨237, true, (116449/250000)⟩, ⟨235, true, (585603/1000000)⟩, ⟨234, true, (438933/1000000)⟩, ⟨59, true, (512761/1000000)⟩, ⟨15, true, (264641/500000)⟩, ⟨37, true, (544669/1000000)⟩, ⟨35, true, (68583/100000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 75, [11, 19, 37], ⟨134, true, (564871/1000000)⟩⟩, ⟨.polynomial 53, [12, 65, 37], ⟨349, true, (10567/20000)⟩⟩, ⟨.polynomial 96, [12, 21, 32], ⟨135, true, (710223/1000000)⟩⟩, ⟨.polynomial 54, [52, 13, 67], ⟨569, false, (118229/250000)⟩⟩, ⟨.polynomial 55, [23, 70, 32], ⟨137, true, (206573/500000)⟩⟩, ⟨.polynomial 103, [64, 34, 33], ⟨156, true, (393837/1000000)⟩⟩, ⟨.polynomial 104, [35, 26, 47], ⟨569, true, (74227/200000)⟩⟩, ⟨.polynomial 105, [83, 80, 82, 11, 61], ⟨29, true, (3869/40000)⟩⟩]
def state57 : List Endpoint := [⟨29, true, (3869/40000)⟩, ⟨569, true, (74227/200000)⟩, ⟨156, true, (393837/1000000)⟩, ⟨137, true, (206573/500000)⟩, ⟨569, false, (118229/250000)⟩, ⟨135, true, (710223/1000000)⟩, ⟨349, true, (10567/20000)⟩, ⟨134, true, (564871/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 106, [86, 51, 15, 80, 59], ⟨38, true, (12363/125000)⟩⟩, ⟨.polynomial 93, [65, 55, 40, 78, 6], ⟨34, false, (800283/1000000)⟩⟩, ⟨.polynomial 56, [17, 52, 41, 77, 60], ⟨39, true, (545579/1000000)⟩⟩, ⟨.polynomial 107, [42, 76, 2, 30, 33], ⟨138, true, (155161/1000000)⟩⟩, ⟨.polynomial 76, [18, 76, 1, 78, 36], ⟨36, true, (229267/1000000)⟩⟩, ⟨.polynomial 77, [15, 55, 45, 80, 63], ⟨239, true, (228237/500000)⟩⟩, ⟨.polynomial 78, [15, 78, 0, 80, 38], ⟨236, true, (193943/1000000)⟩⟩, ⟨.polynomial 59, [84, 3, 83, 12, 61], ⟨358, true, (29547/250000)⟩⟩]
def state58 : List Endpoint := [⟨358, true, (29547/250000)⟩, ⟨236, true, (193943/1000000)⟩, ⟨239, true, (228237/500000)⟩, ⟨36, true, (229267/1000000)⟩, ⟨138, true, (155161/1000000)⟩, ⟨39, true, (545579/1000000)⟩, ⟨34, false, (800283/1000000)⟩, ⟨38, true, (12363/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 8, [42, 80, 14, 82, 40], ⟨346, true, (161311/1000000)⟩⟩, ⟨.polynomial 10, [14, 81, 27, 59, 66], ⟨136, true, (65769/500000)⟩⟩, ⟨.polynomial 11, [26, 82, 85, 84, 42], ⟨356, true, (11727/62500)⟩⟩, ⟨.polynomial 108, [95, 48, 93, 59, 32], ⟨257, true, (51127/500000)⟩⟩, ⟨.polynomial 12, [27, 83, 25, 89, 70], ⟨45, true, (292889/1000000)⟩⟩, ⟨.polynomial 86, [23, 84, 21, 90, 71], ⟨245, true, (259193/1000000)⟩⟩, ⟨.polynomial 87, [30, 80, 89, 81, 72], ⟨579, true, (5917/62500)⟩⟩, ⟨.polynomial 62, [4, 0, 90, 52, 19], ⟨357, true, (199383/1000000)⟩⟩]
def state59 : List Endpoint := [⟨357, true, (199383/1000000)⟩, ⟨579, true, (5917/62500)⟩, ⟨245, true, (259193/1000000)⟩, ⟨45, true, (292889/1000000)⟩, ⟨257, true, (51127/500000)⟩, ⟨356, true, (11727/62500)⟩, ⟨136, true, (65769/500000)⟩, ⟨346, true, (161311/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 95, [55, 81, 97, 19, 71], ⟨139, true, (182057/1000000)⟩⟩, ⟨.polynomial 97, [24, 82, 0, 85, 50], ⟨149, true, (124723/1000000)⟩⟩, ⟨.polynomial 80, [8, 100, 92, 31, 21, 65, 82], ⟨167, true, (200051/1000000)⟩⟩, ⟨.polynomial 81, [93, 31, 60, 66, 91, 101, 83], ⟨679, true, (21891/125000)⟩⟩, ⟨.polynomial 64, [97, 46, 91, 34, 27, 102, 78], ⟨47, true, (140841/500000)⟩⟩, ⟨.polynomial 109, [26, 106, 34, 32, 60, 7, 85], ⟨124, true, (273731/500000)⟩⟩, ⟨.polynomial 24, [27, 51, 35, 15, 61, 70, 86], ⟨126, true, (81763/250000)⟩⟩, ⟨.polynomial 26, [100, 0, 94, 16, 28, 102, 77], ⟨256, true, (222681/1000000)⟩⟩]
def state60 : List Endpoint := [⟨256, true, (222681/1000000)⟩, ⟨126, true, (81763/250000)⟩, ⟨124, true, (273731/500000)⟩, ⟨47, true, (140841/500000)⟩, ⟨679, true, (21891/125000)⟩, ⟨167, true, (200051/1000000)⟩, ⟨149, true, (124723/1000000)⟩, ⟨139, true, (182057/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨256, true, (222681/1000000)⟩, ⟨126, true, (81763/250000)⟩, ⟨124, true, (273731/500000)⟩, ⟨47, true, (140841/500000)⟩, ⟨679, true, (21891/125000)⟩, ⟨167, true, (200051/1000000)⟩, ⟨149, true, (124723/1000000)⟩, ⟨139, true, (182057/1000000)⟩, ⟨357, true, (199383/1000000)⟩, ⟨579, true, (5917/62500)⟩, ⟨45, true, (292889/1000000)⟩, ⟨257, true, (51127/500000)⟩, ⟨356, true, (11727/62500)⟩, ⟨136, true, (65769/500000)⟩, ⟨346, true, (161311/1000000)⟩, ⟨358, true, (29547/250000)⟩, ⟨236, true, (193943/1000000)⟩, ⟨36, true, (229267/1000000)⟩, ⟨39, true, (545579/1000000)⟩, ⟨34, false, (800283/1000000)⟩, ⟨29, true, (3869/40000)⟩, ⟨569, true, (74227/200000)⟩, ⟨156, true, (393837/1000000)⟩, ⟨137, true, (206573/500000)⟩, ⟨135, true, (710223/1000000)⟩, ⟨134, true, (564871/1000000)⟩, ⟨237, true, (116449/250000)⟩, ⟨59, true, (512761/1000000)⟩, ⟨15, true, (264641/500000)⟩, ⟨35, true, (68583/100000)⟩, ⟨146, false, (74641/200000)⟩, ⟨56, false, (190251/500000)⟩, ⟨456, true, (4203/31250)⟩, ⟨16, false, (506509/1000000)⟩, ⟨127, true, (65073/200000)⟩, ⟨17, true, (171641/500000)⟩, ⟨26, true, (21023/200000)⟩, ⟨467, true, (154357/1000000)⟩, ⟨567, true, (110271/1000000)⟩, ⟨13, true, (514739/1000000)⟩, ⟨123, true, (106919/250000)⟩, ⟨379, true, (176237/500000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 26, 27, 29, 31, 33, 36, 37, 39, 41, 45, 47, 48, 49, 50, 53, 55, 61, 63, 64, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 98, [67, 34, 61, 26, 25, 11, 48], ⟨247, true, (52003/200000)⟩⟩, ⟨.polynomial 27, [76, 13, 70, 30, 37, 68, 50], ⟨46, true, (70991/500000)⟩⟩, ⟨.polynomial 88, [12, 15, 34, 41, 0, 26, 46], ⟨56, true, (289313/1000000)⟩⟩, ⟨.polynomial 89, [1, 26, 40, 42, 6, 16, 47], ⟨67, true, (121473/500000)⟩⟩, ⟨.polynomial 82, [73, 27, 41, 44, 3, 17, 48], ⟨267, true, (192287/1000000)⟩⟩, ⟨.polynomial 110, [40, 67, 60, 22, 76, 69, 47], ⟨136, true, (67149/500000)⟩⟩, ⟨.polynomial 90, [30, 4, 34, 20, 45, 38, 60], ⟨146, true, (291443/1000000)⟩⟩, ⟨.polynomial 91, [72, 5, 34, 21, 25, 39, 61], ⟨469, true, (290507/1000000)⟩⟩]
def state61 : List Endpoint := [⟨469, true, (290507/1000000)⟩, ⟨146, true, (291443/1000000)⟩, ⟨136, true, (67149/500000)⟩, ⟨267, true, (192287/1000000)⟩, ⟨67, true, (121473/500000)⟩, ⟨56, true, (289313/1000000)⟩, ⟨46, true, (70991/500000)⟩, ⟨247, true, (52003/200000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 100, [84, 30, 47, 8, 81, 20, 39], ⟨123, true, (443359/1000000)⟩⟩, ⟨.polynomial 111, [85, 30, 27, 9, 29, 21, 40], ⟨239, true, (14303/31250)⟩⟩, ⟨.polynomial 101, [86, 67, 1, 82, 83, 18, 63], ⟨257, true, (51837/500000)⟩⟩, ⟨.polynomial 31, [40, 66, 39, 52, 50, 20, 59], ⟨79, true, (341213/1000000)⟩⟩, ⟨.polynomial 32, [29, 10, 26], ⟨34, true, (6657/12500)⟩⟩, ⟨.polynomial 69, [30, 10, 25], ⟨35, true, (176553/250000)⟩⟩, ⟨.polynomial 70, [31, 10, 78], ⟨37, true, (565213/1000000)⟩⟩, ⟨.polynomial 112, [13, 48, 45], ⟨14, false, (184433/250000)⟩⟩]
def state62 : List Endpoint := [⟨14, false, (184433/250000)⟩, ⟨37, true, (565213/1000000)⟩, ⟨35, true, (176553/250000)⟩, ⟨34, true, (6657/12500)⟩, ⟨79, true, (341213/1000000)⟩, ⟨257, true, (51837/500000)⟩, ⟨239, true, (14303/31250)⟩, ⟨123, true, (443359/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 83, [88, 4, 25], ⟨59, true, (105777/200000)⟩⟩, ⟨.polynomial 35, [33, 86, 31], ⟨234, true, (224127/500000)⟩⟩, ⟨.polynomial 84, [34, 13, 82], ⟨237, true, (47923/100000)⟩⟩, ⟨.polynomial 37, [8, 53, 76], ⟨125, true, (522039/1000000)⟩⟩, ⟨.polynomial 71, [34, 14, 13], ⟨134, true, (146763/250000)⟩⟩, ⟨.polynomial 39, [35, 83, 13], ⟨349, true, (272409/500000)⟩⟩, ⟨.polynomial 102, [34, 16, 44], ⟨135, true, (715767/1000000)⟩⟩, ⟨.polynomial 85, [35, 70, 85], ⟨569, false, (472357/1000000)⟩⟩]
def state63 : List Endpoint := [⟨569, false, (472357/1000000)⟩, ⟨135, true, (715767/1000000)⟩, ⟨349, true, (272409/500000)⟩, ⟨134, true, (146763/250000)⟩, ⟨125, true, (522039/1000000)⟩, ⟨237, true, (47923/100000)⟩, ⟨234, true, (224127/500000)⟩, ⟨59, true, (105777/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 41, [18, 88, 29], ⟨137, true, (427349/1000000)⟩⟩, ⟨.polynomial 42, [89, 87, 29], ⟨379, true, (45141/125000)⟩⟩, ⟨.polynomial 43, [64, 35, 30], ⟨569, true, (380071/1000000)⟩⟩, ⟨.polynomial 44, [9], ⟨123, true, (224127/500000)⟩⟩, ⟨.polynomial 45, [56], ⟨13, true, (264641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [48, 43, 27, 46, 57, 6, 90], ⟨156, true, (406937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [49, 44, 28, 47, 102, 38, 90], ⟨567, true, (111873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [50, 45, 29, 48, 66, 6, 89], ⟨167, true, (202767/1000000)⟩⟩]
def state64 : List Endpoint := [⟨167, true, (202767/1000000)⟩, ⟨567, true, (111873/1000000)⟩, ⟨156, true, (406937/1000000)⟩, ⟨13, true, (264641/500000)⟩, ⟨123, true, (224127/500000)⟩, ⟨569, true, (380071/1000000)⟩, ⟨379, true, (45141/125000)⟩, ⟨137, true, (427349/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [75, 96, 28, 49, 103, 39, 87], ⟨169, true, (61473/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [85, 90, 68, 105, 69, 33, 34], ⟨267, true, (98769/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [86, 91, 69, 106, 21, 101, 13], ⟨347, true, (49293/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [87, 92, 70, 107, 21, 12], ⟨357, true, (50093/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [88, 93, 71, 108, 7, 84], ⟨137, false, (554897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [89, 94, 72, 109, 55, 84, 44], ⟨379, false, (438247/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [90, 95, 73, 110, 36, 70, 31], ⟨467, true, (78833/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,3, true⟩, [88, 51, 39, 55, 115, 93], ⟨36, false, (375707/1000000)⟩⟩]
def state65 : List Endpoint := [⟨36, false, (375707/1000000)⟩, ⟨467, true, (78833/500000)⟩, ⟨379, false, (438247/1000000)⟩, ⟨137, false, (554897/1000000)⟩, ⟨357, true, (50093/250000)⟩, ⟨347, true, (49293/200000)⟩, ⟨267, true, (98769/500000)⟩, ⟨169, true, (61473/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨36, false, (375707/1000000)⟩, ⟨467, true, (78833/500000)⟩, ⟨379, false, (438247/1000000)⟩, ⟨137, false, (554897/1000000)⟩, ⟨357, true, (50093/250000)⟩, ⟨347, true, (49293/200000)⟩, ⟨267, true, (98769/500000)⟩, ⟨169, true, (61473/500000)⟩, ⟨167, true, (202767/1000000)⟩, ⟨567, true, (111873/1000000)⟩, ⟨156, true, (406937/1000000)⟩, ⟨13, true, (264641/500000)⟩, ⟨123, true, (224127/500000)⟩, ⟨569, true, (380071/1000000)⟩, ⟨379, true, (45141/125000)⟩, ⟨137, true, (427349/1000000)⟩, ⟨569, false, (472357/1000000)⟩, ⟨349, true, (272409/500000)⟩, ⟨125, true, (522039/1000000)⟩, ⟨237, true, (47923/100000)⟩, ⟨59, true, (105777/200000)⟩, ⟨14, false, (184433/250000)⟩, ⟨37, true, (565213/1000000)⟩, ⟨79, true, (341213/1000000)⟩, ⟨257, true, (51837/500000)⟩, ⟨239, true, (14303/31250)⟩, ⟨469, true, (290507/1000000)⟩, ⟨146, true, (291443/1000000)⟩, ⟨136, true, (67149/500000)⟩, ⟨67, true, (121473/500000)⟩, ⟨56, true, (289313/1000000)⟩, ⟨46, true, (70991/500000)⟩, ⟨256, true, (222681/1000000)⟩, ⟨124, true, (273731/500000)⟩, ⟨679, true, (21891/125000)⟩, ⟨149, true, (124723/1000000)⟩, ⟨139, true, (182057/1000000)⟩, ⟨356, true, (11727/62500)⟩, ⟨346, true, (161311/1000000)⟩, ⟨358, true, (29547/250000)⟩, ⟨39, true, (545579/1000000)⟩, ⟨29, true, (3869/40000)⟩, ⟨15, true, (264641/500000)⟩, ⟨79, false, (92177/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 24, 25, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 42, 44, 46, 47, 52, 54, 55, 58, 60, 68, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 27, 28, 38, 76, 75, 73], ⟨26, true, (26401/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [49, 58, 16, 5, 66, 57], ⟨579, true, (5931/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [49, 15, 64, 39, 13, 44, 73], ⟨16, true, (367097/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [50, 1, 17, 7, 79, 77, 44], ⟨27, true, (132679/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 2, 18, 8, 15, 46, 75], ⟨17, true, (17861/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [52, 3, 19, 9, 17, 23, 73], ⟨127, true, (68707/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,1, false⟩, [9, 14, 70, 34, 59, 51], ⟨16, false, (12609/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [10, 15, 71, 35, 74, 68, 67], ⟨456, true, (3383/25000)⟩⟩]
def state66 : List Endpoint := [⟨456, true, (3383/25000)⟩, ⟨16, false, (12609/25000)⟩, ⟨127, true, (68707/200000)⟩, ⟨17, true, (17861/50000)⟩, ⟨27, true, (132679/1000000)⟩, ⟨16, true, (367097/1000000)⟩, ⟨579, true, (5931/62500)⟩, ⟨26, true, (26401/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [10, 42, 70, 72, 30, 48], ⟨36, true, (5893/25000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,5, false⟩, [11, 43, 71, 73, 63, 81, 29], ⟨56, false, (14901/40000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [12, 44, 72, 74, 29, 35], ⟨236, true, (24853/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [13, 45, 73, 75, 16, 28], ⟨346, true, (167917/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [14, 46, 74, 76, 16, 77], ⟨356, true, (189793/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [15, 47, 75, 77, 57, 71, 48], ⟨146, false, (46099/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [30, 48, 12, 23, 1, 79], ⟨357, true, (3164/15625)⟩⟩, ⟨.polynomial 113, [6, 46, 3], ⟨34, true, (545619/1000000)⟩⟩]
def state67 : List Endpoint := [⟨34, true, (545619/1000000)⟩, ⟨357, true, (3164/15625)⟩, ⟨146, false, (46099/125000)⟩, ⟨356, true, (189793/1000000)⟩, ⟨346, true, (167917/1000000)⟩, ⟨236, true, (24853/125000)⟩, ⟨56, false, (14901/40000)⟩, ⟨36, true, (5893/25000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 72, [7, 46, 3], ⟨35, true, (357413/500000)⟩⟩, ⟨.polynomial 48, [8, 46, 81], ⟨37, true, (285833/500000)⟩⟩, ⟨.polynomial 0, [90, 13, 75], ⟨15, true, (27161/50000)⟩⟩, ⟨.polynomial 92, [91, 42, 17], ⟨59, true, (529109/1000000)⟩⟩, ⟨.polynomial 50, [9, 89, 8], ⟨234, true, (459741/1000000)⟩⟩, ⟨.polynomial 73, [10, 53, 8], ⟨235, true, (305649/500000)⟩⟩, ⟨.polynomial 74, [11, 28, 86], ⟨237, true, (244681/500000)⟩⟩, ⟨.polynomial 52, [47, 17, 80], ⟨125, true, (540209/1000000)⟩⟩]
def state68 : List Endpoint := [⟨125, true, (540209/1000000)⟩, ⟨237, true, (244681/500000)⟩, ⟨235, true, (305649/500000)⟩, ⟨234, true, (459741/1000000)⟩, ⟨59, true, (529109/1000000)⟩, ⟨15, true, (27161/50000)⟩, ⟨37, true, (285833/500000)⟩, ⟨35, true, (357413/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 75, [12, 52, 51], ⟨134, true, (296829/500000)⟩⟩, ⟨.polynomial 53, [13, 87, 51], ⟨349, true, (8616/15625)⟩⟩, ⟨.polynomial 96, [13, 54, 36], ⟨135, true, (182757/250000)⟩⟩, ⟨.polynomial 55, [55, 91, 35], ⟨137, true, (86013/200000)⟩⟩, ⟨.polynomial 103, [85, 37, 36], ⟨156, true, (10191/25000)⟩⟩, ⟨.polynomial 104, [38, 27, 63], ⟨569, true, (381897/1000000)⟩⟩, ⟨.polynomial 2, [106, 11, 103, 13, 83], ⟨25, true, (22159/125000)⟩⟩, ⟨.polynomial 105, [0, 102, 104, 11, 83], ⟨29, true, (99537/1000000)⟩⟩]
def state69 : List Endpoint := [⟨29, true, (99537/1000000)⟩, ⟨25, true, (22159/125000)⟩, ⟨569, true, (381897/1000000)⟩, ⟨156, true, (10191/25000)⟩, ⟨137, true, (86013/200000)⟩, ⟨135, true, (182757/250000)⟩, ⟨349, true, (8616/15625)⟩, ⟨134, true, (296829/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨29, true, (99537/1000000)⟩, ⟨25, true, (22159/125000)⟩, ⟨569, true, (381897/1000000)⟩, ⟨156, true, (10191/25000)⟩, ⟨137, true, (86013/200000)⟩, ⟨135, true, (182757/250000)⟩, ⟨349, true, (8616/15625)⟩, ⟨134, true, (296829/500000)⟩, ⟨125, true, (540209/1000000)⟩, ⟨237, true, (244681/500000)⟩, ⟨235, true, (305649/500000)⟩, ⟨234, true, (459741/1000000)⟩, ⟨59, true, (529109/1000000)⟩, ⟨15, true, (27161/50000)⟩, ⟨37, true, (285833/500000)⟩, ⟨35, true, (357413/500000)⟩, ⟨34, true, (545619/1000000)⟩, ⟨357, true, (3164/15625)⟩, ⟨146, false, (46099/125000)⟩, ⟨356, true, (189793/1000000)⟩, ⟨56, false, (14901/40000)⟩, ⟨456, true, (3383/25000)⟩, ⟨16, false, (12609/25000)⟩, ⟨127, true, (68707/200000)⟩, ⟨17, true, (17861/50000)⟩, ⟨27, true, (132679/1000000)⟩, ⟨16, true, (367097/1000000)⟩, ⟨26, true, (26401/250000)⟩, ⟨36, false, (375707/1000000)⟩, ⟨467, true, (78833/500000)⟩, ⟨379, false, (438247/1000000)⟩, ⟨137, false, (554897/1000000)⟩, ⟨347, true, (49293/200000)⟩, ⟨169, true, (61473/500000)⟩, ⟨567, true, (111873/1000000)⟩, ⟨13, true, (264641/500000)⟩, ⟨123, true, (224127/500000)⟩, ⟨379, true, (45141/125000)⟩, ⟨14, false, (184433/250000)⟩, ⟨136, true, (67149/500000)⟩, ⟨46, true, (70991/500000)⟩, ⟨256, true, (222681/1000000)⟩, ⟨124, true, (273731/500000)⟩, ⟨139, true, (182057/1000000)⟩, ⟨358, true, (29547/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 39, 41, 43, 44, 46, 53, 60, 63, 64, 65, 68, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 106, [76, 44, 15, 71, 51], ⟨38, true, (102883/1000000)⟩⟩, ⟨.polynomial 93, [57, 47, 36, 70, 6], ⟨34, false, (15501/20000)⟩⟩, ⟨.polynomial 56, [17, 45, 37, 69, 52], ⟨39, true, (567557/1000000)⟩⟩, ⟨.polynomial 107, [38, 68, 2, 42, 31], ⟨138, true, (16779/100000)⟩⟩, ⟨.polynomial 76, [18, 68, 1, 70, 34], ⟨36, true, (241753/1000000)⟩⟩, ⟨.polynomial 77, [15, 48, 41, 72, 55], ⟨239, true, (60237/125000)⟩⟩, ⟨.polynomial 78, [15, 70, 0, 72, 36], ⟨236, true, (206109/1000000)⟩⟩, ⟨.polynomial 59, [76, 3, 75, 12, 53], ⟨358, true, (24607/200000)⟩⟩]
def state70 : List Endpoint := [⟨358, true, (24607/200000)⟩, ⟨236, true, (206109/1000000)⟩, ⟨239, true, (60237/125000)⟩, ⟨36, true, (241753/1000000)⟩, ⟨138, true, (16779/100000)⟩, ⟨39, true, (567557/1000000)⟩, ⟨34, false, (15501/20000)⟩, ⟨38, true, (102883/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 8, [40, 72, 14, 74, 38], ⟨346, true, (169319/1000000)⟩⟩, ⟨.polynomial 10, [14, 73, 28, 52, 58], ⟨136, true, (5447/40000)⟩⟩, ⟨.polynomial 11, [27, 74, 77, 76, 40], ⟨356, true, (47561/250000)⟩⟩, ⟨.polynomial 114, [22, 74, 53, 80, 57], ⟨245, true, (271681/1000000)⟩⟩, ⟨.polynomial 108, [13, 46, 85, 53, 32], ⟨257, true, (27207/250000)⟩⟩, ⟨.polynomial 12, [28, 76, 26, 82, 63], ⟨45, true, (304083/1000000)⟩⟩, ⟨.polynomial 13, [29, 73, 87, 19, 68], ⟨357, true, (203737/1000000)⟩⟩, ⟨.polynomial 115, [20, 76, 7, 78, 63], ⟨345, true, (24719/200000)⟩⟩]
def state71 : List Endpoint := [⟨345, true, (24719/200000)⟩, ⟨357, true, (203737/1000000)⟩, ⟨45, true, (304083/1000000)⟩, ⟨257, true, (27207/250000)⟩, ⟨245, true, (271681/1000000)⟩, ⟨356, true, (47561/250000)⟩, ⟨136, true, (5447/40000)⟩, ⟨346, true, (169319/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 87, [1, 74, 83, 75, 66], ⟨579, true, (95253/1000000)⟩⟩, ⟨.polynomial 95, [52, 74, 89, 21, 64], ⟨139, true, (18823/100000)⟩⟩, ⟨.polynomial 97, [25, 75, 0, 78, 49], ⟨149, true, (131043/1000000)⟩⟩, ⟨.polynomial 116, [46, 22, 45, 60, 39], ⟨126, true, (167497/500000)⟩⟩, ⟨.polynomial 117, [60, 23, 46, 41, 38], ⟨56, true, (72909/250000)⟩⟩, ⟨.polynomial 118, [91, 24, 1, 42, 39], ⟨256, true, (45143/200000)⟩⟩, ⟨.polynomial 81, [88, 34, 59, 1, 86, 95, 78], ⟨679, true, (93083/500000)⟩⟩, ⟨.polynomial 64, [7, 47, 86, 37, 30, 96, 73], ⟨47, true, (29533/100000)⟩⟩]
def state72 : List Endpoint := [⟨47, true, (29533/100000)⟩, ⟨679, true, (93083/500000)⟩, ⟨256, true, (45143/200000)⟩, ⟨56, true, (72909/250000)⟩, ⟨126, true, (167497/500000)⟩, ⟨149, true, (131043/1000000)⟩, ⟨139, true, (18823/100000)⟩, ⟨579, true, (95253/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 109, [29, 99, 37, 35, 59, 12, 80], ⟨124, true, (291497/500000)⟩⟩, ⟨.polynomial 119, [15, 12, 91, 33, 29, 3, 76], ⟨167, true, (215317/1000000)⟩⟩, ⟨.polynomial 24, [31, 53, 39, 19, 61, 4, 82], ⟨126, true, (352117/1000000)⟩⟩, ⟨.polynomial 26, [11, 0, 90, 20, 32, 97, 73], ⟨256, true, (23441/100000)⟩⟩, ⟨.polynomial 98, [12, 51, 91, 37, 35, 15, 78], ⟨247, true, (138961/500000)⟩⟩, ⟨.polynomial 27, [104, 18, 99, 44, 56, 13, 80], ⟨46, true, (73107/500000)⟩⟩, ⟨.polynomial 88, [16, 20, 51, 65, 0, 35, 76], ⟨56, true, (305017/1000000)⟩⟩, ⟨.polynomial 89, [1, 35, 60, 66, 7, 21, 77], ⟨67, true, (129367/500000)⟩⟩]
def state73 : List Endpoint := [⟨67, true, (129367/500000)⟩, ⟨56, true, (305017/1000000)⟩, ⟨46, true, (73107/500000)⟩, ⟨247, true, (138961/500000)⟩, ⟨256, true, (23441/100000)⟩, ⟨126, true, (352117/1000000)⟩, ⟨167, true, (215317/1000000)⟩, ⟨124, true, (291497/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 82, [102, 36, 61, 68, 3, 22, 78], ⟨267, true, (102993/500000)⟩⟩, ⟨.polynomial 110, [57, 97, 90, 28, 105, 99, 78], ⟨136, true, (13963/100000)⟩⟩, ⟨.polynomial 90, [39, 4, 47, 25, 69, 55, 52], ⟨35, true, (366719/500000)⟩⟩, ⟨.polynomial 90, [40, 5, 48, 26, 70, 56, 91], ⟨146, true, (1543/5000)⟩⟩, ⟨.polynomial 91, [103, 6, 48, 27, 33, 57, 92], ⟨469, true, (152803/500000)⟩⟩, ⟨.polynomial 100, [113, 40, 72, 9, 111, 26, 57], ⟨123, true, (482309/1000000)⟩⟩, ⟨.polynomial 111, [114, 40, 35, 10, 38, 27, 58], ⟨239, true, (100661/200000)⟩⟩, ⟨.polynomial 101, [115, 98, 1, 112, 113, 24, 94], ⟨257, true, (6861/62500)⟩⟩]
def state74 : List Endpoint := [⟨257, true, (6861/62500)⟩, ⟨239, true, (100661/200000)⟩, ⟨123, true, (482309/1000000)⟩, ⟨469, true, (152803/500000)⟩, ⟨146, true, (1543/5000)⟩, ⟨35, true, (366719/500000)⟩, ⟨136, true, (13963/100000)⟩, ⟨267, true, (102993/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨257, true, (6861/62500)⟩, ⟨239, true, (100661/200000)⟩, ⟨123, true, (482309/1000000)⟩, ⟨469, true, (152803/500000)⟩, ⟨146, true, (1543/5000)⟩, ⟨35, true, (366719/500000)⟩, ⟨136, true, (13963/100000)⟩, ⟨267, true, (102993/500000)⟩, ⟨67, true, (129367/500000)⟩, ⟨56, true, (305017/1000000)⟩, ⟨46, true, (73107/500000)⟩, ⟨256, true, (23441/100000)⟩, ⟨167, true, (215317/1000000)⟩, ⟨124, true, (291497/500000)⟩, ⟨679, true, (93083/500000)⟩, ⟨149, true, (131043/1000000)⟩, ⟨139, true, (18823/100000)⟩, ⟨579, true, (95253/1000000)⟩, ⟨345, true, (24719/200000)⟩, ⟨45, true, (304083/1000000)⟩, ⟨356, true, (47561/250000)⟩, ⟨346, true, (169319/1000000)⟩, ⟨358, true, (24607/200000)⟩, ⟨236, true, (206109/1000000)⟩, ⟨36, true, (241753/1000000)⟩, ⟨39, true, (567557/1000000)⟩, ⟨34, false, (15501/20000)⟩, ⟨25, true, (22159/125000)⟩, ⟨156, true, (10191/25000)⟩, ⟨134, true, (296829/500000)⟩, ⟨125, true, (540209/1000000)⟩, ⟨235, true, (305649/500000)⟩, ⟨234, true, (459741/1000000)⟩, ⟨15, true, (27161/50000)⟩, ⟨34, true, (545619/1000000)⟩, ⟨146, false, (46099/125000)⟩, ⟨456, true, (3383/25000)⟩, ⟨16, false, (12609/25000)⟩, ⟨17, true, (17861/50000)⟩, ⟨27, true, (132679/1000000)⟩, ⟨26, true, (26401/250000)⟩, ⟨169, true, (61473/500000)⟩, ⟨567, true, (111873/1000000)⟩, ⟨13, true, (264641/500000)⟩, ⟨379, true, (45141/125000)⟩, ⟨14, false, (184433/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 21, 22, 23, 24, 26, 29, 31, 32, 33, 35, 37, 38, 41, 43, 47, 48, 50, 51, 53, 56, 58, 61, 62, 64, 65, 67, 73, 74, 75, 77, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 116] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 120, [34, 60, 29, 73, 43, 63, 45], ⟨357, true, (210341/1000000)⟩⟩, ⟨.polynomial 121, [33, 42, 14, 66, 3, 4, 48], ⟨269, true, (89507/250000)⟩⟩, ⟨.polynomial 31, [7, 60, 35, 46, 45, 19, 53], ⟨79, true, (71831/200000)⟩⟩, ⟨.polynomial 122, [34, 61, 33, 47, 5, 20, 54], ⟨279, true, (6797/20000)⟩⟩, ⟨.polynomial 32, [28, 14, 25], ⟨34, true, (278643/500000)⟩⟩, ⟨.polynomial 70, [29, 13, 72], ⟨37, true, (593487/1000000)⟩⟩, ⟨.polynomial 112, [16, 43, 41], ⟨14, false, (363469/500000)⟩⟩, ⟨.polynomial 83, [80, 4, 24], ⟨59, true, (34213/62500)⟩⟩]
def state75 : List Endpoint := [⟨59, true, (34213/62500)⟩, ⟨14, false, (363469/500000)⟩, ⟨37, true, (593487/1000000)⟩, ⟨34, true, (278643/500000)⟩, ⟨279, true, (6797/20000)⟩, ⟨79, true, (71831/200000)⟩, ⟨269, true, (89507/250000)⟩, ⟨357, true, (210341/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 84, [31, 15, 75], ⟨237, true, (101019/200000)⟩⟩, ⟨.polynomial 123, [9, 5, 26], ⟨259, true, (544879/1000000)⟩⟩, ⟨.polynomial 71, [31, 16, 14], ⟨134, true, (617549/1000000)⟩⟩, ⟨.polynomial 39, [32, 76, 14], ⟨349, true, (22717/40000)⟩⟩, ⟨.polynomial 102, [32, 18, 40], ⟨135, true, (368757/500000)⟩⟩, ⟨.polynomial 41, [19, 80, 25], ⟨137, true, (447947/1000000)⟩⟩, ⟨.polynomial 42, [81, 79, 28], ⟨379, true, (186083/500000)⟩⟩, ⟨.polynomial 43, [57, 32, 29], ⟨569, true, (98323/250000)⟩⟩]
def state76 : List Endpoint := [⟨569, true, (98323/250000)⟩, ⟨379, true, (186083/500000)⟩, ⟨137, true, (447947/1000000)⟩, ⟨135, true, (368757/500000)⟩, ⟨349, true, (22717/40000)⟩, ⟨134, true, (617549/1000000)⟩, ⟨259, true, (544879/1000000)⟩, ⟨237, true, (101019/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 45, [49], ⟨13, true, (27161/50000)⟩⟩, ⟨.polynomial 124, [35], ⟨135, false, (175281/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [44, 39, 28, 42, 51, 5, 82], ⟨156, true, (423221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [45, 40, 29, 43, 92, 18, 82], ⟨567, true, (1799/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [46, 41, 30, 44, 58, 6, 81], ⟨167, true, (217683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [76, 81, 59, 94, 16, 39, 10], ⟨347, true, (25431/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [77, 82, 60, 95, 5, 4], ⟨137, false, (552869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [78, 83, 61, 96, 48, 73, 39], ⟨379, false, (434281/1000000)⟩⟩]
def state77 : List Endpoint := [⟨379, false, (434281/1000000)⟩, ⟨137, false, (552869/1000000)⟩, ⟨347, true, (25431/100000)⟩, ⟨167, true, (217683/1000000)⟩, ⟨567, true, (1799/15625)⟩, ⟨156, true, (423221/1000000)⟩, ⟨135, false, (175281/200000)⟩, ⟨13, true, (27161/50000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [79, 84, 62, 97, 34, 60, 28], ⟨467, true, (20159/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [78, 42, 22, 98, 65, 36, 23], ⟨267, true, (211267/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,3, true⟩, [78, 46, 37, 49, 101, 83], ⟨36, false, (89673/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [79, 47, 38, 50, 66, 21, 100], ⟨67, true, (258829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 9, 34, 48, 103, 55, 102], ⟨26, true, (53213/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [11, 89, 15, 28, 97, 88], ⟨579, true, (23991/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [80, 14, 95, 50, 13, 63, 102], ⟨16, true, (383759/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [81, 1, 16, 30, 14, 64, 103], ⟨17, true, (3729/10000)⟩⟩]
def state78 : List Endpoint := [⟨17, true, (3729/10000)⟩, ⟨16, true, (383759/1000000)⟩, ⟨579, true, (23991/250000)⟩, ⟨26, true, (53213/500000)⟩, ⟨67, true, (258829/1000000)⟩, ⟨36, false, (89673/250000)⟩, ⟨267, true, (211267/1000000)⟩, ⟨467, true, (20159/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨17, true, (3729/10000)⟩, ⟨16, true, (383759/1000000)⟩, ⟨579, true, (23991/250000)⟩, ⟨26, true, (53213/500000)⟩, ⟨67, true, (258829/1000000)⟩, ⟨36, false, (89673/250000)⟩, ⟨267, true, (211267/1000000)⟩, ⟨467, true, (20159/125000)⟩, ⟨379, false, (434281/1000000)⟩, ⟨137, false, (552869/1000000)⟩, ⟨347, true, (25431/100000)⟩, ⟨167, true, (217683/1000000)⟩, ⟨567, true, (1799/15625)⟩, ⟨156, true, (423221/1000000)⟩, ⟨135, false, (175281/200000)⟩, ⟨13, true, (27161/50000)⟩, ⟨379, true, (186083/500000)⟩, ⟨349, true, (22717/40000)⟩, ⟨259, true, (544879/1000000)⟩, ⟨237, true, (101019/200000)⟩, ⟨59, true, (34213/62500)⟩, ⟨14, false, (363469/500000)⟩, ⟨37, true, (593487/1000000)⟩, ⟨79, true, (71831/200000)⟩, ⟨357, true, (210341/1000000)⟩, ⟨257, true, (6861/62500)⟩, ⟨239, true, (100661/200000)⟩, ⟨123, true, (482309/1000000)⟩, ⟨469, true, (152803/500000)⟩, ⟨146, true, (1543/5000)⟩, ⟨136, true, (13963/100000)⟩, ⟨56, true, (305017/1000000)⟩, ⟨46, true, (73107/500000)⟩, ⟨256, true, (23441/100000)⟩, ⟨679, true, (93083/500000)⟩, ⟨149, true, (131043/1000000)⟩, ⟨139, true, (18823/100000)⟩, ⟨345, true, (24719/200000)⟩, ⟨45, true, (304083/1000000)⟩, ⟨358, true, (24607/200000)⟩, ⟨39, true, (567557/1000000)⟩, ⟨79, false, (92177/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 22, 23, 24, 25, 26, 29, 31, 32, 33, 34, 35, 36, 38, 41, 42, 43, 46, 47, 48, 50, 51, 54, 57, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 5,9, true⟩, [45, 2, 16, 24, 45], ⟨579, false, (85241/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [10, 12, 61, 31, 38, 58, 57], ⟨456, true, (136333/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [10, 36, 60, 62, 24, 42], ⟨36, true, (124317/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,5, false⟩, [11, 37, 61, 63, 53, 69, 23], ⟨56, false, (90989/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [12, 38, 62, 64, 23, 30], ⟨236, true, (43189/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,5, false⟩, [13, 39, 63, 65, 51, 30, 23], ⟨256, false, (36287/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [14, 40, 64, 66, 16, 23], ⟨346, true, (176079/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [15, 41, 65, 67, 31, 68], ⟨356, true, (193661/1000000)⟩⟩]
def state79 : List Endpoint := [⟨356, true, (193661/1000000)⟩, ⟨346, true, (176079/1000000)⟩, ⟨256, false, (36287/125000)⟩, ⟨236, true, (43189/200000)⟩, ⟨56, false, (90989/250000)⟩, ⟨36, true, (124317/500000)⟩, ⟨456, true, (136333/1000000)⟩, ⟨579, false, (85241/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [16, 42, 66, 68, 50, 62, 43], ⟨146, false, (182111/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,9, true⟩, [17, 43, 67, 69, 54, 8], ⟨569, false, (116749/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,7, false⟩, [18, 44, 68, 70, 19, 61], ⟨167, false, (296163/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [1, 45, 13, 23, 3, 72], ⟨357, true, (105449/500000)⟩⟩, ⟨.polynomial 113, [9, 44, 5], ⟨34, true, (570927/1000000)⟩⟩, ⟨.polynomial 72, [10, 44, 5], ⟨35, true, (46707/62500)⟩⟩, ⟨.polynomial 48, [11, 18, 74], ⟨37, true, (600463/1000000)⟩⟩, ⟨.polynomial 0, [81, 15, 68], ⟨15, true, (5589/10000)⟩⟩]
def state80 : List Endpoint := [⟨15, true, (5589/10000)⟩, ⟨37, true, (600463/1000000)⟩, ⟨35, true, (46707/62500)⟩, ⟨34, true, (570927/1000000)⟩, ⟨357, true, (105449/500000)⟩, ⟨167, false, (296163/1000000)⟩, ⟨569, false, (116749/250000)⟩, ⟨146, false, (182111/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 92, [82, 39, 18], ⟨59, true, (548119/1000000)⟩⟩, ⟨.polynomial 73, [12, 50, 9], ⟨235, true, (40251/62500)⟩⟩, ⟨.polynomial 74, [13, 24, 78], ⟨237, true, (130053/250000)⟩⟩, ⟨.polynomial 75, [12, 49, 48], ⟨134, true, (624309/1000000)⟩⟩, ⟨.polynomial 53, [13, 78, 48], ⟨349, true, (114937/200000)⟩⟩, ⟨.polynomial 96, [13, 51, 34], ⟨135, true, (23641/31250)⟩⟩, ⟨.polynomial 55, [52, 82, 33], ⟨137, true, (450313/1000000)⟩⟩, ⟨.polynomial 103, [76, 35, 34], ⟨156, true, (425819/1000000)⟩⟩]
def state81 : List Endpoint := [⟨156, true, (425819/1000000)⟩, ⟨137, true, (450313/1000000)⟩, ⟨135, true, (23641/31250)⟩, ⟨349, true, (114937/200000)⟩, ⟨134, true, (624309/1000000)⟩, ⟨237, true, (130053/250000)⟩, ⟨235, true, (40251/62500)⟩, ⟨59, true, (548119/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 104, [36, 26, 58], ⟨569, true, (198633/500000)⟩⟩, ⟨.polynomial 2, [93, 9, 92, 11, 74], ⟨25, true, (9203/50000)⟩⟩, ⟨.polynomial 125, [0, 58, 29, 64, 22], ⟨24, true, (162861/1000000)⟩⟩, ⟨.polynomial 126, [14, 11, 42, 65, 77], ⟨14, true, (552513/1000000)⟩⟩, ⟨.polynomial 106, [96, 67, 14, 92, 74], ⟨38, true, (53747/500000)⟩⟩, ⟨.polynomial 93, [79, 71, 44, 66, 7], ⟨34, false, (373301/500000)⟩⟩, ⟨.polynomial 56, [16, 66, 45, 91, 44], ⟨39, true, (73833/125000)⟩⟩, ⟨.polynomial 107, [46, 90, 2, 61, 36], ⟨138, true, (5709/31250)⟩⟩]
def state82 : List Endpoint := [⟨138, true, (5709/31250)⟩, ⟨39, true, (73833/125000)⟩, ⟨34, false, (373301/500000)⟩, ⟨38, true, (53747/500000)⟩, ⟨14, true, (552513/1000000)⟩, ⟨24, true, (162861/1000000)⟩, ⟨25, true, (9203/50000)⟩, ⟨569, true, (198633/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 76, [17, 90, 1, 92, 40], ⟨36, true, (63769/250000)⟩⟩, ⟨.polynomial 77, [15, 69, 60, 94, 47], ⟨239, true, (104049/200000)⟩⟩, ⟨.polynomial 78, [15, 92, 0, 94, 42], ⟨236, true, (22281/100000)⟩⟩, ⟨.polynomial 59, [72, 3, 97, 13, 77], ⟨358, true, (128897/1000000)⟩⟩, ⟨.polynomial 8, [46, 94, 15, 96, 44], ⟨346, true, (88763/500000)⟩⟩, ⟨.polynomial 10, [15, 95, 29, 73, 82], ⟨136, true, (70923/500000)⟩⟩, ⟨.polynomial 11, [26, 96, 99, 98, 46], ⟨356, true, (193781/1000000)⟩⟩, ⟨.polynomial 127, [11, 37, 71, 96, 30], ⟨45, true, (63763/200000)⟩⟩]
def state83 : List Endpoint := [⟨45, true, (63763/200000)⟩, ⟨356, true, (193781/1000000)⟩, ⟨136, true, (70923/500000)⟩, ⟨346, true, (88763/500000)⟩, ⟨358, true, (128897/1000000)⟩, ⟨236, true, (22281/100000)⟩, ⟨239, true, (104049/200000)⟩, ⟨36, true, (63769/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨45, true, (63763/200000)⟩, ⟨356, true, (193781/1000000)⟩, ⟨136, true, (70923/500000)⟩, ⟨346, true, (88763/500000)⟩, ⟨358, true, (128897/1000000)⟩, ⟨236, true, (22281/100000)⟩, ⟨36, true, (63769/250000)⟩, ⟨138, true, (5709/31250)⟩, ⟨39, true, (73833/125000)⟩, ⟨34, false, (373301/500000)⟩, ⟨24, true, (162861/1000000)⟩, ⟨25, true, (9203/50000)⟩, ⟨569, true, (198633/500000)⟩, ⟨156, true, (425819/1000000)⟩, ⟨137, true, (450313/1000000)⟩, ⟨135, true, (23641/31250)⟩, ⟨134, true, (624309/1000000)⟩, ⟨59, true, (548119/1000000)⟩, ⟨15, true, (5589/10000)⟩, ⟨37, true, (600463/1000000)⟩, ⟨35, true, (46707/62500)⟩, ⟨34, true, (570927/1000000)⟩, ⟨167, false, (296163/1000000)⟩, ⟨146, false, (182111/500000)⟩, ⟨256, false, (36287/125000)⟩, ⟨56, false, (90989/250000)⟩, ⟨456, true, (136333/1000000)⟩, ⟨16, true, (383759/1000000)⟩, ⟨26, true, (53213/500000)⟩, ⟨467, true, (20159/125000)⟩, ⟨137, false, (552869/1000000)⟩, ⟨567, true, (1799/15625)⟩, ⟨135, false, (175281/200000)⟩, ⟨13, true, (27161/50000)⟩, ⟨379, true, (186083/500000)⟩, ⟨14, false, (363469/500000)⟩, ⟨123, true, (482309/1000000)⟩, ⟨56, true, (305017/1000000)⟩, ⟨256, true, (23441/100000)⟩, ⟨139, true, (18823/100000)⟩, ⟨79, false, (92177/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, false, (47399/100000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27, 29, 31, 34, 36, 38, 41, 43, 47, 49, 52, 54, 55, 56, 61, 67, 71, 73, 76, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 128, [11, 13, 18, 38, 25], ⟨125, true, (575311/1000000)⟩⟩, ⟨.polynomial 108, [12, 32, 66, 39, 26], ⟨257, true, (29531/250000)⟩⟩, ⟨.polynomial 129, [13, 14, 19, 40, 27], ⟨259, true, (553927/1000000)⟩⟩, ⟨.polynomial 13, [23, 55, 68, 18, 50], ⟨357, true, (42381/200000)⟩⟩, ⟨.polynomial 115, [19, 58, 8, 60, 47], ⟨345, true, (128433/1000000)⟩⟩, ⟨.polynomial 130, [71, 44, 69, 41, 53], ⟨129, true, (47243/500000)⟩⟩, ⟨.polynomial 131, [39, 62, 24, 22, 38], ⟨14, true, (114213/200000)⟩⟩, ⟨.polynomial 95, [40, 57, 71, 21, 49], ⟨139, true, (194937/1000000)⟩⟩]
def state84 : List Endpoint := [⟨139, true, (194937/1000000)⟩, ⟨14, true, (114213/200000)⟩, ⟨129, true, (47243/500000)⟩, ⟨345, true, (128433/1000000)⟩, ⟨357, true, (42381/200000)⟩, ⟨259, true, (553927/1000000)⟩, ⟨257, true, (29531/250000)⟩, ⟨125, true, (575311/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 97, [24, 58, 0, 61, 38], ⟨149, true, (8613/62500)⟩⟩, ⟨.polynomial 132, [37, 35, 46, 71, 33], ⟨46, true, (147697/1000000)⟩⟩, ⟨.polynomial 116, [38, 23, 37, 48, 35], ⟨126, true, (371679/1000000)⟩⟩, ⟨.polynomial 118, [73, 24, 0, 37, 34], ⟨256, true, (61963/250000)⟩⟩, ⟨.polynomial 118, [36, 35, 74, 25, 38], ⟨126, false, (48507/100000)⟩⟩, ⟨.polynomial 118, [37, 36, 75, 26, 2], ⟨456, false, (88963/500000)⟩⟩, ⟨.polynomial 133, [10, 64, 48, 66, 44], ⟨579, true, (12281/125000)⟩⟩, ⟨.polynomial 63, [11, 79, 0, 48, 49, 33, 59], ⟨17, true, (373287/1000000)⟩⟩]
def state85 : List Endpoint := [⟨17, true, (373287/1000000)⟩, ⟨579, true, (12281/125000)⟩, ⟨456, false, (88963/500000)⟩, ⟨126, false, (48507/100000)⟩, ⟨256, true, (61963/250000)⟩, ⟨126, true, (371679/1000000)⟩, ⟨46, true, (147697/1000000)⟩, ⟨149, true, (8613/62500)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 134, [11, 43, 72, 22, 31, 6, 41], ⟨134, true, (159489/250000)⟩⟩, ⟨.polynomial 64, [12, 1, 73, 36, 0, 82, 49], ⟨47, true, (62711/200000)⟩⟩, ⟨.polynomial 119, [20, 16, 77, 17, 32, 6, 63], ⟨167, true, (241531/1000000)⟩⟩, ⟨.polynomial 135, [78, 16, 53, 7, 76, 17, 64], ⟨679, true, (41101/200000)⟩⟩, ⟨.polynomial 24, [35, 48, 38, 25, 53, 8, 69], ⟨126, true, (387543/1000000)⟩⟩, ⟨.polynomial 26, [16, 0, 77, 26, 36, 83, 62], ⟨256, true, (252833/1000000)⟩⟩, ⟨.polynomial 27, [32, 23, 84, 42, 50, 17, 67], ⟨46, true, (152363/1000000)⟩⟩, ⟨.polynomial 136, [16, 24, 50, 18, 0, 38, 46], ⟨35, true, (755619/1000000)⟩⟩]
def state86 : List Endpoint := [⟨35, true, (755619/1000000)⟩, ⟨46, true, (152363/1000000)⟩, ⟨256, true, (252833/1000000)⟩, ⟨126, true, (387543/1000000)⟩, ⟨679, true, (41101/200000)⟩, ⟨167, true, (241531/1000000)⟩, ⟨47, true, (62711/200000)⟩, ⟨134, true, (159489/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 88, [24, 26, 50, 57, 1, 39, 65], ⟨56, true, (162653/500000)⟩⟩, ⟨.polynomial 88, [25, 27, 51, 58, 2, 40, 50], ⟨134, true, (322217/500000)⟩⟩, ⟨.polynomial 137, [72, 67, 26, 33, 80, 59, 41], ⟨48, false, (691581/1000000)⟩⟩, ⟨.polynomial 89, [4, 41, 56, 60, 9, 29, 68], ⟨67, true, (139177/500000)⟩⟩, ⟨.polynomial 110, [12, 85, 78, 34, 92, 87, 68], ⟨136, true, (3639/25000)⟩⟩, ⟨.polynomial 138, [96, 55, 5, 91, 40, 32, 74], ⟨46, true, (153557/1000000)⟩⟩, ⟨.polynomial 90, [45, 0, 48, 33, 63, 56, 53], ⟨35, true, (99337/125000)⟩⟩, ⟨.polynomial 90, [46, 1, 49, 34, 64, 57, 80], ⟨146, true, (330231/1000000)⟩⟩]
def state87 : List Endpoint := [⟨146, true, (330231/1000000)⟩, ⟨35, true, (99337/125000)⟩, ⟨46, true, (153557/1000000)⟩, ⟨136, true, (3639/25000)⟩, ⟨67, true, (139177/500000)⟩, ⟨48, false, (691581/1000000)⟩, ⟨134, true, (322217/500000)⟩, ⟨56, true, (162653/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨146, true, (330231/1000000)⟩, ⟨35, true, (99337/125000)⟩, ⟨46, true, (153557/1000000)⟩, ⟨136, true, (3639/25000)⟩, ⟨67, true, (139177/500000)⟩, ⟨48, false, (691581/1000000)⟩, ⟨134, true, (322217/500000)⟩, ⟨56, true, (162653/500000)⟩, ⟨256, true, (252833/1000000)⟩, ⟨679, true, (41101/200000)⟩, ⟨167, true, (241531/1000000)⟩, ⟨17, true, (373287/1000000)⟩, ⟨579, true, (12281/125000)⟩, ⟨456, false, (88963/500000)⟩, ⟨126, false, (48507/100000)⟩, ⟨149, true, (8613/62500)⟩, ⟨139, true, (194937/1000000)⟩, ⟨129, true, (47243/500000)⟩, ⟨345, true, (128433/1000000)⟩, ⟨357, true, (42381/200000)⟩, ⟨356, true, (193781/1000000)⟩, ⟨346, true, (88763/500000)⟩, ⟨36, true, (63769/250000)⟩, ⟨39, true, (73833/125000)⟩, ⟨34, false, (373301/500000)⟩, ⟨25, true, (9203/50000)⟩, ⟨156, true, (425819/1000000)⟩, ⟨137, true, (450313/1000000)⟩, ⟨59, true, (548119/1000000)⟩, ⟨15, true, (5589/10000)⟩, ⟨34, true, (570927/1000000)⟩, ⟨167, false, (296163/1000000)⟩, ⟨146, false, (182111/500000)⟩, ⟨56, false, (90989/250000)⟩, ⟨456, true, (136333/1000000)⟩, ⟨26, true, (53213/500000)⟩, ⟨467, true, (20159/125000)⟩, ⟨567, true, (1799/15625)⟩, ⟨135, false, (175281/200000)⟩, ⟨13, true, (27161/50000)⟩, ⟨379, true, (186083/500000)⟩, ⟨14, false, (363469/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 16, 17, 18, 19, 23, 24, 26, 27, 28, 33, 35, 38, 40, 41, 43, 45, 46, 49, 50, 53, 54, 55, 57, 58, 60, 61, 63, 64, 65, 66, 67, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 91, [59, 2, 28, 21, 23, 34, 48], ⟨469, true, (12979/40000)⟩⟩, ⟨.polynomial 139, [40, 37, 28, 3, 12, 22, 33], ⟨37, true, (612327/1000000)⟩⟩, ⟨.polynomial 140, [41, 1, 18, 4, 65, 23, 34], ⟨39, true, (305727/500000)⟩⟩, ⟨.polynomial 141, [1, 53, 43, 32, 0, 54, 41], ⟨79, true, (367199/1000000)⟩⟩, ⟨.polynomial 100, [70, 30, 43, 12, 69, 24, 37], ⟨123, true, (535687/1000000)⟩⟩, ⟨.polynomial 101, [71, 56, 0, 69, 70, 24, 52], ⟨257, true, (7403/62500)⟩⟩, ⟨.polynomial 120, [36, 57, 12, 70, 45, 60, 47], ⟨357, true, (112491/500000)⟩⟩, ⟨.polynomial 142, [32, 17, 15, 18, 42, 58, 40], ⟨127, true, (25541/62500)⟩⟩]
def state88 : List Endpoint := [⟨127, true, (25541/62500)⟩, ⟨357, true, (112491/500000)⟩, ⟨257, true, (7403/62500)⟩, ⟨123, true, (535687/1000000)⟩, ⟨79, true, (367199/1000000)⟩, ⟨39, true, (305727/500000)⟩, ⟨37, true, (612327/1000000)⟩, ⟨469, true, (12979/40000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 143, [42, 19, 15, 60, 10, 59, 39], ⟨45, true, (161103/500000)⟩⟩, ⟨.polynomial 144, [43, 1, 17, 61, 70, 60, 40], ⟨245, true, (148357/500000)⟩⟩, ⟨.polynomial 145, [35, 19, 18, 6, 45, 22, 43], ⟨279, true, (387743/1000000)⟩⟩, ⟨.polynomial 31, [12, 60, 40, 51, 50, 23, 49], ⟨79, true, (382563/1000000)⟩⟩, ⟨.polynomial 32, [34, 14, 33], ⟨34, true, (586159/1000000)⟩⟩, ⟨.polynomial 70, [35, 17, 71], ⟨37, true, (62643/100000)⟩⟩, ⟨.polynomial 146, [16, 47, 27], ⟨45, false, (15533/40000)⟩⟩, ⟨.polynomial 33, [79, 26, 66], ⟨15, true, (559287/1000000)⟩⟩]
def state89 : List Endpoint := [⟨15, true, (559287/1000000)⟩, ⟨45, false, (15533/40000)⟩, ⟨37, true, (62643/100000)⟩, ⟨34, true, (586159/1000000)⟩, ⟨79, true, (382563/1000000)⟩, ⟨279, true, (387743/1000000)⟩, ⟨245, true, (148357/500000)⟩, ⟨45, true, (161103/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 83, [80, 4, 28], ⟨59, true, (573811/1000000)⟩⟩, ⟨.polynomial 147, [78, 31, 49], ⟨124, false, (189073/250000)⟩⟩, ⟨.polynomial 37, [12, 10, 69], ⟨125, true, (77513/125000)⟩⟩, ⟨.polynomial 123, [13, 8, 31], ⟨259, true, (604439/1000000)⟩⟩, ⟨.polynomial 71, [41, 23, 20], ⟨134, true, (653317/1000000)⟩⟩, ⟨.polynomial 39, [42, 77, 20], ⟨349, true, (595001/1000000)⟩⟩, ⟨.polynomial 40, [15, 62, 34], ⟨359, true, (173849/250000)⟩⟩, ⟨.polynomial 41, [26, 81, 33], ⟨137, true, (480091/1000000)⟩⟩]
def state90 : List Endpoint := [⟨137, true, (480091/1000000)⟩, ⟨359, true, (173849/250000)⟩, ⟨349, true, (595001/1000000)⟩, ⟨134, true, (653317/1000000)⟩, ⟨259, true, (604439/1000000)⟩, ⟨125, true, (77513/125000)⟩, ⟨124, false, (189073/250000)⟩, ⟨59, true, (573811/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 42, [82, 80, 33], ⟨379, true, (78301/200000)⟩⟩, ⟨.polynomial 148, [76, 62, 35], ⟨156, true, (449667/1000000)⟩⟩, ⟨.polynomial 43, [63, 38, 35], ⟨569, true, (418889/1000000)⟩⟩, ⟨.polynomial 45, [11], ⟨13, true, (559287/1000000)⟩⟩, ⟨.polynomial 124, [46], ⟨135, false, (871567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 50, 31, 51, 93, 22, 83], ⟨567, true, (24029/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [76, 81, 41, 94, 17, 48, 9], ⟨347, true, (266893/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [77, 82, 42, 95, 3, 2], ⟨137, false, (54713/100000)⟩⟩]
def state91 : List Endpoint := [⟨137, false, (54713/100000)⟩, ⟨347, true, (266893/1000000)⟩, ⟨567, true, (24029/200000)⟩, ⟨135, false, (871567/1000000)⟩, ⟨13, true, (559287/1000000)⟩, ⟨569, true, (418889/1000000)⟩, ⟨156, true, (449667/1000000)⟩, ⟨379, true, (78301/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨137, false, (54713/100000)⟩, ⟨347, true, (266893/1000000)⟩, ⟨567, true, (24029/200000)⟩, ⟨135, false, (871567/1000000)⟩, ⟨13, true, (559287/1000000)⟩, ⟨569, true, (418889/1000000)⟩, ⟨156, true, (449667/1000000)⟩, ⟨379, true, (78301/200000)⟩, ⟨137, true, (480091/1000000)⟩, ⟨359, true, (173849/250000)⟩, ⟨349, true, (595001/1000000)⟩, ⟨259, true, (604439/1000000)⟩, ⟨125, true, (77513/125000)⟩, ⟨124, false, (189073/250000)⟩, ⟨59, true, (573811/1000000)⟩, ⟨15, true, (559287/1000000)⟩, ⟨45, false, (15533/40000)⟩, ⟨37, true, (62643/100000)⟩, ⟨245, true, (148357/500000)⟩, ⟨45, true, (161103/500000)⟩, ⟨357, true, (112491/500000)⟩, ⟨257, true, (7403/62500)⟩, ⟨123, true, (535687/1000000)⟩, ⟨39, true, (305727/500000)⟩, ⟨469, true, (12979/40000)⟩, ⟨146, true, (330231/1000000)⟩, ⟨46, true, (153557/1000000)⟩, ⟨136, true, (3639/25000)⟩, ⟨48, false, (691581/1000000)⟩, ⟨56, true, (162653/500000)⟩, ⟨256, true, (252833/1000000)⟩, ⟨679, true, (41101/200000)⟩, ⟨167, true, (241531/1000000)⟩, ⟨17, true, (373287/1000000)⟩, ⟨579, true, (12281/125000)⟩, ⟨149, true, (8613/62500)⟩, ⟨139, true, (194937/1000000)⟩, ⟨129, true, (47243/500000)⟩, ⟨345, true, (128433/1000000)⟩, ⟨356, true, (193781/1000000)⟩, ⟨25, true, (9203/50000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 27, 29, 31, 32, 34, 35, 37, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 52, 57, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [45, 49, 33, 61, 23, 42, 36], ⟨379, false, (8543/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [4, 7, 28, 40, 64, 41, 63], ⟨26, true, (108207/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [44, 7, 56, 41, 6, 17, 62], ⟨16, true, (204993/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [45, 8, 57, 42, 25, 15, 40], ⟨126, true, (80969/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 38, 11, 24, 8, 19, 64], ⟨17, true, (198139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [47, 39, 12, 25, 27, 17, 42], ⟨127, true, (21267/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 5,1, true⟩, [48, 40, 13, 26, 9, 54], ⟨157, false, (13021/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 5,9, true⟩, [49, 41, 14, 27, 49], ⟨579, false, (68251/500000)⟩⟩]
def state92 : List Endpoint := [⟨579, false, (68251/500000)⟩, ⟨157, false, (13021/100000)⟩, ⟨127, true, (21267/50000)⟩, ⟨17, true, (198139/500000)⟩, ⟨126, true, (80969/200000)⟩, ⟨16, true, (204993/500000)⟩, ⟨26, true, (108207/1000000)⟩, ⟨379, false, (8543/20000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [8, 40, 64, 35, 46, 61, 60], ⟨456, true, (140257/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [8, 40, 63, 65, 26, 32], ⟨36, true, (134757/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,5, false⟩, [9, 41, 64, 66, 57, 71, 24], ⟨56, false, (349651/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,5, false⟩, [10, 42, 65, 67, 54, 32, 22], ⟨256, false, (66929/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [11, 43, 66, 68, 13, 22], ⟨346, true, (187653/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [12, 44, 67, 69, 33, 22], ⟨356, true, (100193/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,1, true⟩, [13, 45, 68, 70, 22, 50], ⟨136, true, (18371/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,9, false⟩, [14, 46, 69, 71, 14], ⟨369, false, (25729/200000)⟩⟩]
def state93 : List Endpoint := [⟨369, false, (25729/200000)⟩, ⟨136, true, (18371/125000)⟩, ⟨356, true, (100193/500000)⟩, ⟨346, true, (187653/1000000)⟩, ⟨256, false, (66929/250000)⟩, ⟨56, false, (349651/1000000)⟩, ⟨36, true, (134757/500000)⟩, ⟨456, true, (140257/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [15, 47, 70, 72, 57, 66, 51], ⟨146, false, (356793/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,1, true⟩, [16, 48, 71, 73, 20, 10, 65], ⟨156, false, (10003/20000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,9, true⟩, [17, 49, 72, 74, 60, 10], ⟨569, false, (56853/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,9, false⟩, [1, 51, 21, 68, 61, 55, 3], ⟨379, false, (409187/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [2, 52, 22, 69, 73, 11], ⟨457, true, (931/10000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,9, false⟩, [3, 53, 23, 70, 69, 26], ⟨579, true, (10023/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [3, 53, 0, 24, 8, 31], ⟨357, true, (227853/1000000)⟩⟩, ⟨.polynomial 72, [13, 52, 9], ⟨35, true, (397603/500000)⟩⟩]
def state94 : List Endpoint := [⟨35, true, (397603/500000)⟩, ⟨357, true, (227853/1000000)⟩, ⟨579, true, (10023/100000)⟩, ⟨457, true, (931/10000)⟩, ⟨379, false, (409187/1000000)⟩, ⟨569, false, (56853/125000)⟩, ⟨156, false, (10003/20000)⟩, ⟨146, false, (356793/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨35, true, (397603/500000)⟩, ⟨357, true, (227853/1000000)⟩, ⟨579, true, (10023/100000)⟩, ⟨457, true, (931/10000)⟩, ⟨379, false, (409187/1000000)⟩, ⟨146, false, (356793/1000000)⟩, ⟨136, true, (18371/125000)⟩, ⟨356, true, (100193/500000)⟩, ⟨346, true, (187653/1000000)⟩, ⟨256, false, (66929/250000)⟩, ⟨56, false, (349651/1000000)⟩, ⟨456, true, (140257/1000000)⟩, ⟨127, true, (21267/50000)⟩, ⟨17, true, (198139/500000)⟩, ⟨126, true, (80969/200000)⟩, ⟨16, true, (204993/500000)⟩, ⟨26, true, (108207/1000000)⟩, ⟨347, true, (266893/1000000)⟩, ⟨379, true, (78301/200000)⟩, ⟨137, true, (480091/1000000)⟩, ⟨124, false, (189073/250000)⟩, ⟨45, false, (15533/40000)⟩, ⟨245, true, (148357/500000)⟩, ⟨45, true, (161103/500000)⟩, ⟨257, true, (7403/62500)⟩, ⟨123, true, (535687/1000000)⟩, ⟨469, true, (12979/40000)⟩, ⟨146, true, (330231/1000000)⟩, ⟨46, true, (153557/1000000)⟩, ⟨48, false, (691581/1000000)⟩, ⟨256, true, (252833/1000000)⟩, ⟨345, true, (128433/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 25, 31, 32, 37, 40, 42, 43, 45, 46, 48, 49, 50, 52, 54, 62, 65, 67, 68, 70, 73, 74, 75, 78, 79, 80, 81, 82, 83, 85, 86, 87] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 0, [45, 13, 36], ⟨15, true, (291139/500000)⟩⟩, ⟨.polynomial 73, [34, 31, 8], ⟨236, false, (29977/100000)⟩⟩, ⟨.polynomial 52, [26, 14, 38], ⟨125, true, (159197/250000)⟩⟩, ⟨.polynomial 53, [11, 42, 29], ⟨349, true, (75641/125000)⟩⟩, ⟨.polynomial 149, [5, 23, 40], ⟨135, true, (50059/62500)⟩⟩, ⟨.polynomial 1, [6, 23, 7], ⟨359, true, (179897/250000)⟩⟩, ⟨.polynomial 150, [9, 43, 42], ⟨145, true, (2791/10000)⟩⟩, ⟨.polynomial 2, [54, 6, 53, 7, 42], ⟨25, true, (194103/1000000)⟩⟩]
def state95 : List Endpoint := [⟨25, true, (194103/1000000)⟩, ⟨145, true, (2791/10000)⟩, ⟨359, true, (179897/250000)⟩, ⟨135, true, (50059/62500)⟩, ⟨349, true, (75641/125000)⟩, ⟨125, true, (159197/250000)⟩, ⟨236, false, (29977/100000)⟩, ⟨15, true, (291139/500000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 151, [31, 23, 36, 7, 18], ⟨14, true, (25341/40000)⟩⟩, ⟨.polynomial 152, [1, 52, 25, 31, 18], ⟨24, true, (37471/200000)⟩⟩, ⟨.polynomial 153, [30, 19, 53, 7, 24], ⟨245, false, (4423/12500)⟩⟩, ⟨.polynomial 154, [36, 51, 55, 17, 9], ⟨138, true, (42357/200000)⟩⟩, ⟨.polynomial 59, [43, 0, 54, 7, 44], ⟨358, true, (141037/1000000)⟩⟩, ⟨.polynomial 8, [30, 52, 9, 54, 17], ⟨346, true, (12387/62500)⟩⟩, ⟨.polynomial 11, [15, 53, 8, 55, 18], ⟨356, true, (107667/500000)⟩⟩, ⟨.polynomial 155, [5, 42, 6, 58, 35], ⟨46, true, (159711/1000000)⟩⟩]
def state96 : List Endpoint := [⟨46, true, (159711/1000000)⟩, ⟨356, true, (107667/500000)⟩, ⟨346, true, (12387/62500)⟩, ⟨358, true, (141037/1000000)⟩, ⟨138, true, (42357/200000)⟩, ⟨245, false, (4423/12500)⟩, ⟨24, true, (37471/200000)⟩, ⟨14, true, (25341/40000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨46, true, (159711/1000000)⟩, ⟨356, true, (107667/500000)⟩, ⟨346, true, (12387/62500)⟩, ⟨358, true, (141037/1000000)⟩, ⟨245, false, (4423/12500)⟩, ⟨14, true, (25341/40000)⟩, ⟨25, true, (194103/1000000)⟩, ⟨145, true, (2791/10000)⟩, ⟨146, false, (356793/1000000)⟩, ⟨56, false, (349651/1000000)⟩, ⟨456, true, (140257/1000000)⟩, ⟨45, false, (15533/40000)⟩, ⟨48, false, (691581/1000000)⟩, ⟨256, true, (252833/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 5, 7, 8, 9, 21, 26, 27, 37, 45, 46, 49, 50, 54, 58] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 127, [5, 10, 0, 7, 8], ⟨45, true, (186987/500000)⟩⟩, ⟨.polynomial 127, [12, 9, 1, 8, 6], ⟨456, false, (148339/1000000)⟩⟩, ⟨.polynomial 156, [14, 0, 2, 18, 1], ⟨468, false, (234603/1000000)⟩⟩, ⟨.polynomial 157, [5, 19, 20, 13, 0], ⟨345, true, (67083/500000)⟩⟩, ⟨.polynomial 158, [13, 18, 10, 5, 17], ⟨35, false, (438009/500000)⟩⟩, ⟨.polynomial 159, [11, 15, 4, 18, 9], ⟨56, true, (344159/1000000)⟩⟩, ⟨.polynomial 160, [5, 7, 0, 2, 4], ⟨35, true, (854149/1000000)⟩⟩, ⟨.polynomial 160, [2, 5, 6, 8, 1], ⟨345, false, (17949/125000)⟩⟩]
def state97 : List Endpoint := [⟨345, false, (17949/125000)⟩, ⟨35, true, (854149/1000000)⟩, ⟨56, true, (344159/1000000)⟩, ⟨35, false, (438009/500000)⟩, ⟨345, true, (67083/500000)⟩, ⟨468, false, (234603/1000000)⟩, ⟨456, false, (148339/1000000)⟩, ⟨45, true, (186987/500000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 161, [1, 24, 7, 11, 0], ⟨58, true, (36821/40000)⟩⟩]
def state98 : List Endpoint := [⟨58, true, (36821/40000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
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
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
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
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  exact false_of_endpoints (index := areaIndex (0,5,8))
    (l := 0) (u := 24) (low := (36821/40000)) (high := (220/251))
    hstate98 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmmp
