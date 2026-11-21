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

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpm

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,8,1) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨459, false, (1301727731/2761000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨137, false, (1278449219558399/1968781250000000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (320137699773/687500000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (1301727731/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1301727731/2761000000))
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
    cap_seed hs (3,1,7) false (1278449219558399/1968781250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1278449219558399/1968781250000000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (320137699773/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-320137699773/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    signed_clause hs C12.terms (by simpa [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C13.terms (by
      have h := p.upper_area.1
      norm_num [C13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C14.terms (by
      have h := p.upper_area.2
      norm_num [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 29, 22], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [64, 51, 61, 56, 18], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 2, [65, 34, 0, 46, 17], ⟨123, true, (10833/100000)⟩⟩, ⟨.polynomial 3, [35, 31, 34, 33, 5], ⟨356, true, (14089/125000)⟩⟩, ⟨.polynomial 4, [59, 26, 53, 36, 17], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 5, [65, 37, 55, 2, 10], ⟨13, true, (28299/250000)⟩⟩, ⟨.polynomial 6, [59, 28, 55, 35, 5], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 7, [47, 54, 34, 64, 46, 55, 12], ⟨49, true, (217171/1000000)⟩⟩]
def state0 : List Endpoint := [⟨49, true, (217171/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨13, true, (28299/250000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨356, true, (14089/125000)⟩, ⟨123, true, (10833/100000)⟩, ⟨13, true, (54497/500000)⟩, ⟨357, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [40, 67, 58, 51, 2, 45, 23], ⟨126, true, (461/4000)⟩⟩, ⟨.polynomial 9, [41, 61, 59, 43, 3, 35, 24], ⟨146, true, (461/4000)⟩⟩, ⟨.polynomial 10, [72, 31, 2, 47, 67, 36, 16], ⟨56, true, (3043/25000)⟩⟩, ⟨.polynomial 11, [60, 4, 33], ⟨15, true, (288863/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (288863/1000000)⟩⟩, ⟨.polynomial 13, [40], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 14, [46], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [31, 49, 67, 69, 64, 10, 40], ⟨567, true, (101939/1000000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨56, true, (3043/25000)⟩, ⟨146, true, (461/4000)⟩, ⟨126, true, (461/4000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [32, 50, 68, 70, 9, 45, 39], ⟨167, true, (115043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [32, 13, 6, 71, 68, 50, 41], ⟨468, true, (58459/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [31, 40, 11, 67, 33, 32], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [32, 41, 12, 68, 31, 30], ⟨78, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [33, 42, 13, 69, 79, 57, 11], ⟨267, true, (19227/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [34, 43, 14, 70, 77, 57, 56], ⟨347, true, (189991/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [35, 44, 15, 71, 9, 25], ⟨137, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 42, 68, 69, 86, 65, 64], ⟨236, true, (29129/250000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (29129/250000)⟩, ⟨137, false, (23551/40000)⟩, ⟨347, true, (189991/1000000)⟩, ⟨267, true, (19227/200000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨468, true, (58459/500000)⟩, ⟨167, true, (115043/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [34, 20, 61, 0, 84, 11, 12], ⟨16, true, (73749/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [35, 21, 62, 1, 83, 78, 74], ⟨67, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [34, 54, 5, 2, 66, 62, 51], ⟨456, true, (123653/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,9, true⟩, [34, 0, 64, 65, 31, 27], ⟨569, false, (122711/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 18, 58, 62, 91, 90, 88], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [32, 51, 58, 24, 39, 38], ⟨237, false, (327399/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 13, 58, 60, 65, 8], ⟨346, true, (98869/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [8, 14, 59, 61, 63, 26], ⟨356, true, (17107/125000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (17107/125000)⟩, ⟨346, true, (98869/1000000)⟩, ⟨237, false, (327399/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨569, false, (122711/200000)⟩, ⟨456, true, (123653/1000000)⟩, ⟨67, true, (28993/250000)⟩, ⟨16, true, (73749/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨356, true, (17107/125000)⟩, ⟨346, true, (98869/1000000)⟩, ⟨237, false, (327399/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨569, false, (122711/200000)⟩, ⟨67, true, (28993/250000)⟩, ⟨16, true, (73749/500000)⟩, ⟨236, true, (29129/250000)⟩, ⟨137, false, (23551/40000)⟩, ⟨267, true, (19227/200000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨468, true, (58459/500000)⟩, ⟨167, true, (115043/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 33, 35, 39, 42, 45, 47, 48, 50, 51, 52, 54, 55, 56, 57, 59, 60, 62, 64, 65, 67, 68, 69, 70, 73, 77, 79, 81, 84, 87, 88, 92, 93, 94, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [8, 13, 35, 36, 40, 34, 33], ⟨456, true, (6417/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 31, 32, 34, 53, 52, 51], ⟨27, true, (136967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 32, 33, 35, 51, 50, 19], ⟨37, true, (324563/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [7, 30, 32, 17, 21, 9, 48], ⟨17, true, (32737/250000)⟩⟩, ⟨.polynomial 15, [56, 26], ⟨25, true, (87459/500000)⟩⟩, ⟨.polynomial 16, [8, 52, 47], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 17, [53, 50, 18], ⟨48, true, (151459/500000)⟩⟩, ⟨.polynomial 18, [53, 3, 37], ⟨15, true, (79237/250000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (79237/250000)⟩, ⟨48, true, (151459/500000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨17, true, (32737/250000)⟩, ⟨37, true, (324563/1000000)⟩, ⟨27, true, (136967/1000000)⟩, ⟨456, true, (6417/50000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 19, [15, 17, 43], ⟨237, true, (305651/1000000)⟩⟩, ⟨.polynomial 20, [51, 50, 8], ⟨245, true, (15717/50000)⟩⟩, ⟨.polynomial 21, [46, 45, 23], ⟨137, true, (301043/1000000)⟩⟩, ⟨.polynomial 22, [25, 40, 38], ⟨569, true, (287939/1000000)⟩⟩, ⟨.polynomial 23, [60, 48, 29, 12, 33], ⟨36, true, (101303/1000000)⟩⟩, ⟨.polynomial 24, [52, 45, 51, 47, 28], ⟨148, true, (217287/1000000)⟩⟩, ⟨.polynomial 25, [62, 48, 6, 54, 35], ⟨45, true, (106631/500000)⟩⟩, ⟨.polynomial 26, [32, 45, 7, 4, 36], ⟨17, true, (139509/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (139509/1000000)⟩, ⟨45, true, (106631/500000)⟩, ⟨148, true, (217287/1000000)⟩, ⟨36, true, (101303/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨137, true, (301043/1000000)⟩, ⟨245, true, (15717/50000)⟩, ⟨237, true, (305651/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 8, [53, 19, 8, 23, 33, 57, 41], ⟨126, true, (33083/200000)⟩⟩, ⟨.polynomial 27, [2, 53, 16, 34, 64, 54, 33], ⟨56, true, (168443/1000000)⟩⟩, ⟨.polynomial 9, [55, 65, 10, 19, 35, 17, 43], ⟨146, true, (30337/200000)⟩⟩, ⟨.polynomial 28, [6, 66, 20], ⟨34, true, (73293/250000)⟩⟩, ⟨.polynomial 11, [66, 4, 50], ⟨15, true, (325509/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (325509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [48, 23, 69, 9, 6, 11, 53], ⟨167, true, (121979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 23, 5, 10, 16, 61, 55], ⟨468, true, (7861/62500)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (7861/62500)⟩, ⟨167, true, (121979/1000000)⟩, ⟨13, true, (325509/1000000)⟩, ⟨15, true, (325509/1000000)⟩, ⟨34, true, (73293/250000)⟩, ⟨146, true, (30337/200000)⟩, ⟨56, true, (168443/1000000)⟩, ⟨126, true, (33083/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [48, 54, 8, 70, 27, 65, 7], ⟨267, true, (13323/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [49, 55, 9, 71, 5, 65, 64], ⟨347, true, (2393/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [50, 56, 10, 72, 4, 47], ⟨137, false, (583611/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [51, 57, 11, 73, 20, 59, 13], ⟨478, true, (140093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [38, 56, 72, 33, 81, 19, 71], ⟨236, true, (23977/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [52, 29, 70, 0, 27, 26, 75], ⟨67, true, (12959/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [32, 65, 5, 1, 20, 70, 63], ⟨456, true, (64701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 12, 67, 32, 84, 25, 81], ⟨26, true, (60043/500000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (60043/500000)⟩, ⟨456, true, (64701/500000)⟩, ⟨67, true, (12959/100000)⟩, ⟨236, true, (23977/200000)⟩, ⟨478, true, (140093/1000000)⟩, ⟨137, false, (583611/1000000)⟩, ⟨347, true, (2393/12500)⟩, ⟨267, true, (13323/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨26, true, (60043/500000)⟩, ⟨456, true, (64701/500000)⟩, ⟨67, true, (12959/100000)⟩, ⟨236, true, (23977/200000)⟩, ⟨478, true, (140093/1000000)⟩, ⟨137, false, (583611/1000000)⟩, ⟨347, true, (2393/12500)⟩, ⟨267, true, (13323/125000)⟩, ⟨468, true, (7861/62500)⟩, ⟨167, true, (121979/1000000)⟩, ⟨13, true, (325509/1000000)⟩, ⟨15, true, (325509/1000000)⟩, ⟨34, true, (73293/250000)⟩, ⟨148, true, (217287/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨137, true, (301043/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨237, false, (327399/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 20, 21, 26, 27, 34, 42, 43, 48, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 85] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [24, 31, 15, 22, 10, 11], ⟨17, true, (73169/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 37, 38, 41, 7], ⟨346, true, (3999/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 11, 38, 39, 40, 24], ⟨356, true, (138067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [26, 34, 35, 37, 19, 20, 52], ⟨27, true, (141129/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [27, 35, 36, 38, 16, 52, 14], ⟨37, true, (337497/1000000)⟩⟩, ⟨.polynomial 15, [21, 30], ⟨25, true, (189959/1000000)⟩⟩, ⟨.polynomial 16, [6, 53, 49], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 17, [54, 52, 15], ⟨48, true, (9743/31250)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (9743/31250)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨37, true, (337497/1000000)⟩, ⟨27, true, (141129/1000000)⟩, ⟨356, true, (138067/1000000)⟩, ⟨346, true, (3999/40000)⟩, ⟨17, true, (73169/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 18, [54, 7, 39], ⟨15, true, (166169/500000)⟩⟩, ⟨.polynomial 19, [12, 16, 45], ⟨237, true, (319469/1000000)⟩⟩, ⟨.polynomial 20, [53, 52, 11], ⟨245, true, (157701/500000)⟩⟩, ⟨.polynomial 21, [48, 47, 20], ⟨137, true, (307979/1000000)⟩⟩, ⟨.polynomial 23, [60, 49, 22, 9, 36], ⟨36, true, (4299/40000)⟩⟩, ⟨.polynomial 26, [23, 44, 4, 1, 37], ⟨17, true, (151313/1000000)⟩⟩, ⟨.polynomial 8, [52, 14, 5, 17, 24, 56, 42], ⟨126, true, (175077/1000000)⟩⟩, ⟨.polynomial 9, [53, 62, 6, 13, 25, 16, 43], ⟨146, true, (399/2500)⟩⟩]
def state9 : List Endpoint := [⟨146, true, (399/2500)⟩, ⟨126, true, (175077/1000000)⟩, ⟨17, true, (151313/1000000)⟩, ⟨36, true, (4299/40000)⟩, ⟨137, true, (307979/1000000)⟩, ⟨245, true, (157701/500000)⟩, ⟨237, true, (319469/1000000)⟩, ⟨15, true, (166169/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [3, 63, 14], ⟨34, true, (6009/20000)⟩⟩, ⟨.polynomial 11, [63, 3, 48], ⟨15, true, (337313/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (337313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [48, 17, 66, 6, 5, 7, 51], ⟨167, true, (497/4000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [40, 56, 22, 7, 12, 59, 24], ⟨468, true, (128167/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [48, 52, 7, 67, 21, 63, 6], ⟨267, true, (54191/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [49, 53, 8, 68, 5, 63, 62], ⟨347, true, (38493/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [50, 54, 9, 69, 4, 47], ⟨137, false, (581947/1000000)⟩⟩]
def state10 : List Endpoint := [⟨137, false, (581947/1000000)⟩, ⟨347, true, (38493/200000)⟩, ⟨267, true, (54191/500000)⟩, ⟨468, true, (128167/1000000)⟩, ⟨167, true, (497/4000)⟩, ⟨13, true, (337313/1000000)⟩, ⟨15, true, (337313/1000000)⟩, ⟨34, true, (6009/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [51, 55, 10, 70, 16, 57, 37], ⟨478, true, (141341/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [44, 55, 70, 27, 75, 15, 69], ⟨236, true, (3801/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [52, 23, 68, 0, 22, 21, 72], ⟨67, true, (66011/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [45, 63, 5, 1, 16, 68, 61], ⟨456, true, (32409/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 12, 65, 26, 78, 21, 77], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [53, 60, 17, 51, 10, 11], ⟨17, true, (77157/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 66, 67, 70, 7], ⟨346, true, (4017/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 11, 67, 68, 69, 53], ⟨356, true, (69231/500000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (69231/500000)⟩, ⟨346, true, (4017/40000)⟩, ⟨17, true, (77157/500000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (32409/250000)⟩, ⟨67, true, (66011/500000)⟩, ⟨236, true, (3801/31250)⟩, ⟨478, true, (141341/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨356, true, (69231/500000)⟩, ⟨346, true, (4017/40000)⟩, ⟨17, true, (77157/500000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (32409/250000)⟩, ⟨67, true, (66011/500000)⟩, ⟨236, true, (3801/31250)⟩, ⟨478, true, (141341/1000000)⟩, ⟨267, true, (54191/500000)⟩, ⟨468, true, (128167/1000000)⟩, ⟨167, true, (497/4000)⟩, ⟨13, true, (337313/1000000)⟩, ⟨34, true, (6009/20000)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨148, true, (217287/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨237, false, (327399/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 25, 26, 45, 46, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [22, 30, 31, 33, 13, 14, 48], ⟨27, true, (144119/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 31, 32, 34, 13, 48, 12], ⟨37, true, (344321/1000000)⟩⟩, ⟨.polynomial 15, [15, 26], ⟨25, true, (191899/1000000)⟩⟩, ⟨.polynomial 16, [6, 49, 45], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 17, [50, 48, 13], ⟨48, true, (314167/1000000)⟩⟩, ⟨.polynomial 18, [50, 7, 35], ⟨15, true, (170157/500000)⟩⟩, ⟨.polynomial 19, [12, 14, 41], ⟨237, true, (161507/500000)⟩⟩, ⟨.polynomial 20, [49, 48, 11], ⟨245, true, (78909/250000)⟩⟩]
def state12 : List Endpoint := [⟨245, true, (78909/250000)⟩, ⟨237, true, (161507/500000)⟩, ⟨15, true, (170157/500000)⟩, ⟨48, true, (314167/1000000)⟩, ⟨24, true, (61297/200000)⟩, ⟨25, true, (191899/1000000)⟩, ⟨37, true, (344321/1000000)⟩, ⟨27, true, (144119/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [44, 43, 18], ⟨137, true, (1241/4000)⟩⟩, ⟨.polynomial 23, [56, 45, 20, 9, 32], ⟨36, true, (54743/500000)⟩⟩, ⟨.polynomial 26, [21, 40, 4, 1, 33], ⟨17, true, (5/32)⟩⟩, ⟨.polynomial 8, [48, 14, 5, 17, 22, 52, 38], ⟨126, true, (35683/200000)⟩⟩, ⟨.polynomial 9, [49, 58, 6, 13, 23, 16, 39], ⟨146, true, (162517/1000000)⟩⟩, ⟨.polynomial 28, [3, 59, 14], ⟨34, true, (302911/1000000)⟩⟩, ⟨.polynomial 11, [59, 3, 44], ⟨15, true, (1369/4000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (1369/4000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (1369/4000)⟩, ⟨15, true, (1369/4000)⟩, ⟨34, true, (302911/1000000)⟩, ⟨146, true, (162517/1000000)⟩, ⟨126, true, (35683/200000)⟩, ⟨17, true, (5/32)⟩, ⟨36, true, (54743/500000)⟩, ⟨137, true, (1241/4000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [44, 17, 62, 6, 5, 7, 47], ⟨167, true, (125137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 52, 22, 7, 12, 55, 24], ⟨468, true, (25759/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 48, 7, 63, 21, 59, 6], ⟨267, true, (27227/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [45, 49, 8, 64, 5, 59, 58], ⟨347, true, (48203/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [46, 50, 9, 65, 4, 43], ⟨137, false, (145313/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [47, 51, 10, 66, 16, 53, 36], ⟨478, true, (70839/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [40, 51, 66, 27, 71, 15, 65], ⟨236, true, (763/6250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [48, 23, 64, 0, 22, 21, 68], ⟨67, true, (417/3125)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (417/3125)⟩, ⟨236, true, (763/6250)⟩, ⟨478, true, (70839/500000)⟩, ⟨137, false, (145313/250000)⟩, ⟨347, true, (48203/250000)⟩, ⟨267, true, (27227/250000)⟩, ⟨468, true, (25759/200000)⟩, ⟨167, true, (125137/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [41, 59, 5, 1, 16, 64, 57], ⟨456, true, (64847/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 12, 61, 26, 74, 21, 73], ⟨26, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [49, 56, 17, 47, 10, 11], ⟨17, true, (157459/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 62, 63, 66, 7], ⟨346, true, (503/5000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 11, 63, 64, 65, 49], ⟨356, true, (34657/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [51, 59, 60, 62, 25, 26, 77], ⟨27, true, (28901/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 60, 61, 63, 16, 77, 14], ⟨37, true, (10837/31250)⟩⟩, ⟨.polynomial 15, [27, 55], ⟨25, true, (192149/1000000)⟩⟩]
def state15 : List Endpoint := [⟨25, true, (192149/1000000)⟩, ⟨37, true, (10837/31250)⟩, ⟨27, true, (28901/200000)⟩, ⟨356, true, (34657/250000)⟩, ⟨346, true, (503/5000)⟩, ⟨17, true, (157459/1000000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (64847/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨25, true, (192149/1000000)⟩, ⟨37, true, (10837/31250)⟩, ⟨27, true, (28901/200000)⟩, ⟨356, true, (34657/250000)⟩, ⟨346, true, (503/5000)⟩, ⟨17, true, (157459/1000000)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (64847/500000)⟩, ⟨67, true, (417/3125)⟩, ⟨236, true, (763/6250)⟩, ⟨478, true, (70839/500000)⟩, ⟨267, true, (27227/250000)⟩, ⟨468, true, (25759/200000)⟩, ⟨167, true, (125137/1000000)⟩, ⟨13, true, (1369/4000)⟩, ⟨148, true, (217287/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨237, false, (327399/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [6, 46, 42], ⟨24, true, (38317/125000)⟩⟩, ⟨.polynomial 17, [47, 45, 13], ⟨48, true, (62959/200000)⟩⟩, ⟨.polynomial 18, [47, 7, 32], ⟨15, true, (343459/1000000)⟩⟩, ⟨.polynomial 19, [12, 14, 38], ⟨237, true, (80997/250000)⟩⟩, ⟨.polynomial 20, [46, 45, 11], ⟨245, true, (157847/500000)⟩⟩, ⟨.polynomial 21, [41, 40, 18], ⟨137, true, (311137/1000000)⟩⟩, ⟨.polynomial 23, [53, 42, 20, 9, 29], ⟨36, true, (110331/1000000)⟩⟩, ⟨.polynomial 26, [21, 37, 4, 1, 30], ⟨17, true, (31647/200000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (31647/200000)⟩, ⟨36, true, (110331/1000000)⟩, ⟨137, true, (311137/1000000)⟩, ⟨245, true, (157847/500000)⟩, ⟨237, true, (80997/250000)⟩, ⟨15, true, (343459/1000000)⟩, ⟨48, true, (62959/200000)⟩, ⟨24, true, (38317/125000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 8, [45, 14, 5, 17, 22, 49, 35], ⟨126, true, (179591/1000000)⟩⟩, ⟨.polynomial 9, [46, 55, 6, 13, 23, 16, 36], ⟨146, true, (163699/1000000)⟩⟩, ⟨.polynomial 28, [3, 56, 14], ⟨34, true, (303931/1000000)⟩⟩, ⟨.polynomial 11, [56, 3, 41], ⟨15, true, (68847/200000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (68847/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 17, 59, 6, 5, 7, 44], ⟨167, true, (31373/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [33, 49, 22, 7, 12, 52, 24], ⟨468, true, (128983/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 45, 7, 60, 21, 56, 6], ⟨267, true, (109081/1000000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (109081/1000000)⟩, ⟨468, true, (128983/1000000)⟩, ⟨167, true, (31373/250000)⟩, ⟨13, true, (68847/200000)⟩, ⟨15, true, (68847/200000)⟩, ⟨34, true, (303931/1000000)⟩, ⟨146, true, (163699/1000000)⟩, ⟨126, true, (179591/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [42, 46, 8, 61, 5, 56, 55], ⟨347, true, (48239/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [43, 47, 9, 62, 4, 40], ⟨137, false, (145243/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [44, 48, 10, 63, 16, 50, 33], ⟨478, true, (70883/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [37, 48, 63, 27, 68, 15, 62], ⟨236, true, (122203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [45, 23, 61, 0, 22, 21, 65], ⟨67, true, (66913/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [38, 56, 5, 1, 16, 61, 54], ⟨456, true, (12971/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [42, 12, 58, 26, 71, 21, 70], ⟨26, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [46, 53, 17, 44, 10, 11], ⟨17, true, (158721/1000000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (158721/1000000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (12971/100000)⟩, ⟨67, true, (66913/500000)⟩, ⟨236, true, (122203/1000000)⟩, ⟨478, true, (70883/500000)⟩, ⟨137, false, (145243/250000)⟩, ⟨347, true, (48239/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 59, 60, 63, 7], ⟨346, true, (1573/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 11, 60, 61, 62, 46], ⟨356, true, (69347/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [48, 56, 57, 59, 25, 26, 74], ⟨27, true, (72277/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 57, 58, 60, 16, 74, 14], ⟨37, true, (69559/200000)⟩⟩, ⟨.polynomial 15, [27, 52], ⟨25, true, (192181/1000000)⟩⟩, ⟨.polynomial 16, [6, 75, 71], ⟨24, true, (306543/1000000)⟩⟩, ⟨.polynomial 17, [76, 74, 15], ⟨48, true, (314983/1000000)⟩⟩, ⟨.polynomial 18, [76, 7, 61], ⟨15, true, (344721/1000000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (344721/1000000)⟩, ⟨48, true, (314983/1000000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨37, true, (69559/200000)⟩, ⟨27, true, (72277/500000)⟩, ⟨356, true, (69347/500000)⟩, ⟨346, true, (1573/15625)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 19, [12, 16, 67], ⟨237, true, (81071/250000)⟩⟩, ⟨.polynomial 21, [69, 68, 19], ⟨137, true, (77873/250000)⟩⟩, ⟨.polynomial 29, [21, 69, 6, 70, 16], ⟨36, true, (110777/1000000)⟩⟩, ⟨.polynomial 26, [22, 65, 3, 1, 58], ⟨17, true, (159033/1000000)⟩⟩, ⟨.polynomial 8, [73, 13, 4, 16, 23, 77, 63], ⟨126, true, (180031/1000000)⟩⟩, ⟨.polynomial 9, [74, 83, 5, 12, 24, 15, 64], ⟨146, true, (41043/250000)⟩⟩, ⟨.polynomial 28, [3, 84, 13], ⟨34, true, (304449/1000000)⟩⟩, ⟨.polynomial 11, [84, 3, 69], ⟨15, true, (345033/1000000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (345033/1000000)⟩, ⟨34, true, (304449/1000000)⟩, ⟨146, true, (41043/250000)⟩, ⟨126, true, (180031/1000000)⟩, ⟨17, true, (159033/1000000)⟩, ⟨36, true, (110777/1000000)⟩, ⟨137, true, (77873/250000)⟩, ⟨237, true, (81071/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨15, true, (345033/1000000)⟩, ⟨34, true, (304449/1000000)⟩, ⟨146, true, (41043/250000)⟩, ⟨126, true, (180031/1000000)⟩, ⟨17, true, (159033/1000000)⟩, ⟨36, true, (110777/1000000)⟩, ⟨137, true, (77873/250000)⟩, ⟨237, true, (81071/250000)⟩, ⟨48, true, (314983/1000000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨37, true, (69559/200000)⟩, ⟨27, true, (72277/500000)⟩, ⟨356, true, (69347/500000)⟩, ⟨346, true, (1573/15625)⟩, ⟨26, true, (120543/1000000)⟩, ⟨67, true, (66913/500000)⟩, ⟨478, true, (70883/500000)⟩, ⟨148, true, (217287/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 12, [0], ⟨13, true, (345033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [31, 15, 49, 6, 5, 7, 34], ⟨167, true, (25127/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [23, 39, 18, 7, 10, 42, 19], ⟨468, true, (129051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [31, 35, 7, 50, 18, 46, 6], ⟨267, true, (13643/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [32, 36, 8, 51, 5, 46, 45], ⟨347, true, (193029/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [33, 37, 9, 52, 4, 30], ⟨137, false, (29043/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [34, 38, 10, 53, 14, 40, 24], ⟨478, true, (141793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [27, 38, 53, 23, 58, 14, 52], ⟨236, true, (122241/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (122241/1000000)⟩, ⟨478, true, (141793/1000000)⟩, ⟨137, false, (29043/50000)⟩, ⟨347, true, (193029/1000000)⟩, ⟨267, true, (13643/125000)⟩, ⟨468, true, (129051/1000000)⟩, ⟨167, true, (25127/200000)⟩, ⟨13, true, (345033/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [35, 21, 51, 0, 20, 19, 55], ⟨67, true, (26793/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [31, 11, 47, 23, 60, 18, 59], ⟨26, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [35, 42, 16, 33, 9, 10], ⟨17, true, (39807/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 9, 48, 49, 52, 6], ⟨346, true, (100703/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 10, 49, 50, 51, 35], ⟨356, true, (138721/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [37, 45, 46, 48, 22, 23, 63], ⟨27, true, (144561/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 46, 47, 49, 15, 63, 13], ⟨37, true, (174137/500000)⟩⟩, ⟨.polynomial 15, [24, 41], ⟨25, true, (96093/500000)⟩⟩]
def state22 : List Endpoint := [⟨25, true, (96093/500000)⟩, ⟨37, true, (174137/500000)⟩, ⟨27, true, (144561/1000000)⟩, ⟨356, true, (138721/1000000)⟩, ⟨346, true, (100703/1000000)⟩, ⟨17, true, (39807/250000)⟩, ⟨26, true, (3767/31250)⟩, ⟨67, true, (26793/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 16, [6, 64, 60], ⟨24, true, (19159/62500)⟩⟩, ⟨.polynomial 17, [65, 63, 14], ⟨48, true, (315051/1000000)⟩⟩, ⟨.polynomial 18, [65, 7, 50], ⟨15, true, (86307/250000)⟩⟩, ⟨.polynomial 19, [11, 15, 56], ⟨237, true, (64877/200000)⟩⟩, ⟨.polynomial 21, [58, 57, 18], ⟨137, true, (62327/200000)⟩⟩, ⟨.polynomial 29, [20, 58, 6, 59, 15], ⟨36, true, (111003/1000000)⟩⟩, ⟨.polynomial 26, [21, 54, 3, 1, 47], ⟨17, true, (79677/500000)⟩⟩, ⟨.polynomial 8, [62, 13, 4, 15, 22, 66, 52], ⟨126, true, (90101/500000)⟩⟩]
def state23 : List Endpoint := [⟨126, true, (90101/500000)⟩, ⟨17, true, (79677/500000)⟩, ⟨36, true, (111003/1000000)⟩, ⟨137, true, (62327/200000)⟩, ⟨237, true, (64877/200000)⟩, ⟨15, true, (86307/250000)⟩, ⟨48, true, (315051/1000000)⟩, ⟨24, true, (19159/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 28, [2, 72, 12], ⟨34, true, (152353/500000)⟩⟩, ⟨.polynomial 11, [72, 2, 57], ⟨15, true, (172677/500000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (172677/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [57, 15, 75, 5, 4, 6, 60], ⟨167, true, (31423/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [49, 65, 19, 6, 10, 68, 21], ⟨468, true, (129079/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 61, 6, 76, 19, 72, 5], ⟨267, true, (109169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [58, 62, 7, 77, 5, 72, 71], ⟨347, true, (38613/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [59, 63, 8, 78, 4, 56], ⟨137, false, (290407/500000)⟩⟩]
def state24 : List Endpoint := [⟨137, false, (290407/500000)⟩, ⟨347, true, (38613/200000)⟩, ⟨267, true, (109169/1000000)⟩, ⟨468, true, (129079/1000000)⟩, ⟨167, true, (31423/250000)⟩, ⟨13, true, (172677/500000)⟩, ⟨15, true, (172677/500000)⟩, ⟨34, true, (152353/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨137, false, (290407/500000)⟩, ⟨347, true, (38613/200000)⟩, ⟨267, true, (109169/1000000)⟩, ⟨468, true, (129079/1000000)⟩, ⟨167, true, (31423/250000)⟩, ⟨13, true, (172677/500000)⟩, ⟨15, true, (172677/500000)⟩, ⟨34, true, (152353/500000)⟩, ⟨17, true, (79677/500000)⟩, ⟨137, true, (62327/200000)⟩, ⟨237, true, (64877/200000)⟩, ⟨48, true, (315051/1000000)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩, ⟨37, true, (174137/500000)⟩, ⟨27, true, (144561/1000000)⟩, ⟨356, true, (138721/1000000)⟩, ⟨26, true, (3767/31250)⟩, ⟨67, true, (26793/200000)⟩, ⟨148, true, (217287/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 16, 17, 18, 19, 22, 23, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [27, 31, 8, 45, 11, 33, 19], ⟨478, true, (70901/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [22, 31, 45, 19, 50, 11, 44], ⟨236, true, (61127/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [28, 18, 44, 0, 17, 16, 47], ⟨67, true, (134027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [28, 34, 12, 26, 8, 9], ⟨17, true, (159433/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 8, 40, 41, 44, 5], ⟨346, true, (100717/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 9, 41, 42, 43, 28], ⟨356, true, (34683/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [30, 37, 38, 40, 18, 19, 54], ⟨27, true, (72281/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 38, 39, 41, 14, 54, 12], ⟨37, true, (348499/1000000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (348499/1000000)⟩, ⟨27, true, (72281/500000)⟩, ⟨356, true, (34683/250000)⟩, ⟨346, true, (100717/1000000)⟩, ⟨17, true, (159433/1000000)⟩, ⟨67, true, (134027/1000000)⟩, ⟨236, true, (61127/500000)⟩, ⟨478, true, (70901/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 17, [54, 52, 11], ⟨48, true, (315079/1000000)⟩⟩, ⟨.polynomial 18, [54, 5, 40], ⟨15, true, (345433/1000000)⟩⟩, ⟨.polynomial 19, [8, 12, 46], ⟨237, true, (324423/1000000)⟩⟩, ⟨.polynomial 21, [48, 47, 15], ⟨137, true, (77923/250000)⟩⟩, ⟨.polynomial 29, [17, 48, 4, 49, 12], ⟨36, true, (111099/1000000)⟩⟩, ⟨.polynomial 26, [18, 44, 3, 1, 38], ⟨17, true, (159483/1000000)⟩⟩, ⟨.polynomial 8, [52, 31, 4, 12, 19, 56, 42], ⟨126, true, (18027/100000)⟩⟩, ⟨.polynomial 28, [2, 61, 10], ⟨34, true, (19051/62500)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (19051/62500)⟩, ⟨126, true, (18027/100000)⟩, ⟨17, true, (159483/1000000)⟩, ⟨36, true, (111099/1000000)⟩, ⟨137, true, (77923/250000)⟩, ⟨237, true, (324423/1000000)⟩, ⟨15, true, (345433/1000000)⟩, ⟨48, true, (315079/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 11, [61, 2, 47], ⟨15, true, (345483/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (345483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [47, 13, 64, 5, 4, 6, 50], ⟨167, true, (31429/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [41, 55, 16, 6, 10, 58, 18], ⟨468, true, (129091/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 51, 6, 65, 37, 62, 5], ⟨267, true, (54589/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [48, 52, 7, 66, 5, 62, 61], ⟨347, true, (4827/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [49, 53, 8, 67, 4, 47], ⟨137, false, (145199/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [50, 54, 9, 68, 14, 56, 42], ⟨478, true, (70903/500000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (70903/500000)⟩, ⟨137, false, (145199/250000)⟩, ⟨347, true, (4827/25000)⟩, ⟨267, true, (54589/500000)⟩, ⟨468, true, (129091/1000000)⟩, ⟨167, true, (31429/250000)⟩, ⟨13, true, (345483/1000000)⟩, ⟨15, true, (345483/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [45, 54, 68, 21, 73, 13, 67], ⟨236, true, (61129/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 19, 67, 0, 18, 17, 70], ⟨67, true, (16757/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [51, 57, 14, 49, 8, 9], ⟨17, true, (31903/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 8, 63, 64, 67, 5], ⟨346, true, (50361/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 9, 64, 65, 66, 51], ⟨356, true, (138737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 60, 61, 63, 13, 76, 11], ⟨37, true, (174297/500000)⟩⟩, ⟨.polynomial 17, [76, 74, 10], ⟨48, true, (315091/1000000)⟩⟩, ⟨.polynomial 18, [76, 4, 62], ⟨15, true, (69103/200000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (69103/200000)⟩, ⟨48, true, (315091/1000000)⟩, ⟨37, true, (174297/500000)⟩, ⟨356, true, (138737/1000000)⟩, ⟨346, true, (50361/500000)⟩, ⟨17, true, (31903/200000)⟩, ⟨67, true, (16757/125000)⟩, ⟨236, true, (61129/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨15, true, (69103/200000)⟩, ⟨48, true, (315091/1000000)⟩, ⟨37, true, (174297/500000)⟩, ⟨356, true, (138737/1000000)⟩, ⟨346, true, (50361/500000)⟩, ⟨67, true, (16757/125000)⟩, ⟨236, true, (61129/500000)⟩, ⟨478, true, (70903/500000)⟩, ⟨137, false, (145199/250000)⟩, ⟨267, true, (54589/500000)⟩, ⟨167, true, (31429/250000)⟩, ⟨13, true, (345483/1000000)⟩, ⟨27, true, (72281/500000)⟩, ⟨26, true, (3767/31250)⟩, ⟨569, true, (287939/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 25, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [6, 9, 29], ⟨237, true, (81109/250000)⟩⟩, ⟨.polynomial 21, [31, 30, 11], ⟨137, true, (77929/250000)⟩⟩, ⟨.polynomial 29, [13, 31, 4, 32, 10], ⟨36, true, (111139/1000000)⟩⟩, ⟨.polynomial 26, [14, 28, 3, 1, 22], ⟨17, true, (9971/62500)⟩⟩, ⟨.polynomial 8, [35, 17, 4, 10, 15, 39, 26], ⟨126, true, (180297/1000000)⟩⟩, ⟨.polynomial 28, [2, 44, 9], ⟨34, true, (304861/1000000)⟩⟩, ⟨.polynomial 11, [44, 2, 31], ⟨15, true, (5399/15625)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (5399/15625)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (5399/15625)⟩, ⟨15, true, (5399/15625)⟩, ⟨34, true, (304861/1000000)⟩, ⟨126, true, (180297/1000000)⟩, ⟨17, true, (9971/62500)⟩, ⟨36, true, (111139/1000000)⟩, ⟨137, true, (77929/250000)⟩, ⟨237, true, (81109/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [31, 12, 47, 5, 4, 6, 34], ⟨167, true, (5029/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [25, 38, 14, 6, 10, 41, 16], ⟨468, true, (16137/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [31, 35, 6, 48, 23, 45, 5], ⟨267, true, (54591/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [32, 36, 7, 49, 5, 45, 44], ⟨347, true, (193087/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [33, 37, 8, 50, 4, 31], ⟨137, false, (580789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [28, 37, 50, 18, 54, 12, 49], ⟨236, true, (6113/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [34, 17, 49, 0, 26, 16, 52], ⟨67, true, (33517/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [34, 40, 13, 32, 7, 8], ⟨17, true, (159549/1000000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (159549/1000000)⟩, ⟨67, true, (33517/250000)⟩, ⟨236, true, (6113/50000)⟩, ⟨137, false, (580789/1000000)⟩, ⟨347, true, (193087/1000000)⟩, ⟨267, true, (54591/500000)⟩, ⟨468, true, (16137/125000)⟩, ⟨167, true, (5029/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 7, 45, 46, 49, 4], ⟨346, true, (4029/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 8, 46, 47, 48, 34], ⟨356, true, (69369/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 43, 44, 45, 12, 58, 10], ⟨37, true, (348633/1000000)⟩⟩, ⟨.polynomial 17, [58, 56, 9], ⟨48, true, (39387/125000)⟩⟩, ⟨.polynomial 18, [58, 4, 45], ⟨15, true, (345549/1000000)⟩⟩, ⟨.polynomial 30, [7, 56, 3], ⟨235, true, (176999/500000)⟩⟩, ⟨.polynomial 19, [8, 11, 51], ⟨237, true, (162221/500000)⟩⟩, ⟨.polynomial 21, [53, 52, 14], ⟨137, true, (12469/40000)⟩⟩]
def state31 : List Endpoint := [⟨137, true, (12469/40000)⟩, ⟨237, true, (162221/500000)⟩, ⟨235, true, (176999/500000)⟩, ⟨15, true, (345549/1000000)⟩, ⟨48, true, (39387/125000)⟩, ⟨37, true, (348633/1000000)⟩, ⟨356, true, (69369/500000)⟩, ⟨346, true, (4029/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨137, true, (12469/40000)⟩, ⟨237, true, (162221/500000)⟩, ⟨235, true, (176999/500000)⟩, ⟨15, true, (345549/1000000)⟩, ⟨48, true, (39387/125000)⟩, ⟨37, true, (348633/1000000)⟩, ⟨346, true, (4029/40000)⟩, ⟨67, true, (33517/250000)⟩, ⟨236, true, (6113/50000)⟩, ⟨137, false, (580789/1000000)⟩, ⟨13, true, (5399/15625)⟩, ⟨26, true, (3767/31250)⟩, ⟨569, true, (287939/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 16, 37, 38, 39, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 59, 60, 61, 62, 63, 65] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 29, [10, 22, 5, 23, 9], ⟨36, true, (22231/200000)⟩⟩, ⟨.polynomial 26, [11, 20, 4, 1, 15], ⟨17, true, (159557/1000000)⟩⟩, ⟨.polynomial 8, [26, 13, 5, 10, 12, 27, 18], ⟨126, true, (45077/250000)⟩⟩, ⟨.polynomial 11, [31, 1, 22], ⟨15, true, (345557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [21, 10, 33, 3, 0, 28, 25], ⟨156, true, (333819/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [20, 24, 3, 33, 16, 30, 2], ⟨267, true, (109183/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [19, 24, 33, 13, 36, 7, 32], ⟨236, true, (122261/1000000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (122261/1000000)⟩, ⟨267, true, (109183/1000000)⟩, ⟨156, true, (333819/1000000)⟩, ⟨15, true, (345557/1000000)⟩, ⟨126, true, (45077/250000)⟩, ⟨17, true, (159557/1000000)⟩, ⟨36, true, (22231/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-39387/125000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-176999/500000),[])]
def factor2 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-122261/1000000),[])]
def factor3 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-287939/1000000),[])]
def factor4 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-162221/500000),[])]
def factor5 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-109183/1000000),[])]
def factor6 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-333819/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (39387/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((39387/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (176999/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((176999/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (122261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((122261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (287939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((287939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (162221/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((162221/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (109183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((109183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (333819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((333819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(15823/31250)), ((529671/1000000),(220/251)), ((26571/62500),(220/251)), ((529671/1000000),(220/251)), ((64719/125000),(220/251)), ((152221/500000),(713673/1000000)), ((43301/200000),(2981/5000)), ((105951/500000),(161721/250000)), ((13771/25000),(220/251)), ((702049/1000000),1), ((31/251),(561399/1000000)), ((31/251),(508989/1000000)), ((691809/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(15823/31250)), ((529671/1000000),(220/251)), ((26571/62500),(220/251)), ((529671/1000000),(220/251)), ((64719/125000),(220/251)), ((4132/15625),(45491/62500)), ((162367/1000000),(149899/250000)), ((105951/500000),(161721/250000)), ((4403/8000),(220/251)), ((702049/1000000),1), ((31/251),(561399/1000000)), ((31/251),(532741/1000000)), ((691809/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(26571/62500)⟩, ⟨0,11,false,(561399/1000000)⟩, ⟨1,1,false,(522497/1000000)⟩, ⟨2,7,true,(162367/1000000)⟩, ⟨3,12,false,(532741/1000000)⟩, ⟨4,1,false,(15823/31250)⟩, ⟨5,6,true,(4132/15625)⟩, ⟨6,6,false,(45491/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,9,true,(13771/25000)⟩, ⟨8,7,true,(43301/200000)⟩, ⟨9,6,true,(152221/500000)⟩, ⟨3,12,false,(508989/1000000)⟩, ⟨10,7,false,(598199/1000000)⟩, ⟨6,6,false,(713673/1000000)⟩, ⟨10,7,false,(2981/5000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  exact coordinate_bounds p hbox hs hstate32


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((9950558372041/125500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-142307997639/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((8481384040861/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2389058841/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-18955629/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((105631167527/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4086688033/196093750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1560011437861/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((18468804302179/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((57523186659/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨145, false, (17677471/31375000)⟩, ⟨137, false, (1278449219558399/1968781250000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (1635618763/1968781250)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (5337138917483/7843750000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (13697529/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1839285879/3906250000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (4443808360891/15687500000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (17677471/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((17677471/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (1278449219558399/1968781250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1278449219558399/1968781250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1635618763/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1635618763/1968781250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (5337138917483/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((5337138917483/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13697529/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13697529/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1839285879/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1839285879/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (4443808360891/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-4443808360891/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    signed_clause hs C12.terms (by simpa [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C13.terms (by
      have h := p.upper_area.1
      norm_num [C13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C14.terms (by
      have h := p.upper_area.2
      norm_num [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 28, 21], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [63, 50, 60, 55, 16], ⟨13, true, (110527/1000000)⟩⟩, ⟨.polynomial 2, [64, 33, 0, 45, 15], ⟨123, true, (54409/500000)⟩⟩, ⟨.polynomial 3, [34, 30, 33, 32, 5], ⟨356, true, (14089/125000)⟩⟩, ⟨.polynomial 4, [58, 25, 52, 35, 15], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 5, [64, 36, 54, 2, 9], ⟨13, true, (114233/1000000)⟩⟩, ⟨.polynomial 6, [58, 27, 54, 34, 5], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 7, [46, 53, 33, 63, 45, 54, 11], ⟨49, true, (13787/62500)⟩⟩]
def state0 : List Endpoint := [⟨49, true, (13787/62500)⟩, ⟨17, true, (102863/1000000)⟩, ⟨13, true, (114233/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨356, true, (14089/125000)⟩, ⟨123, true, (54409/500000)⟩, ⟨13, true, (110527/1000000)⟩, ⟨357, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [39, 66, 57, 50, 2, 44, 21], ⟨126, true, (721/6250)⟩⟩, ⟨.polynomial 9, [40, 60, 58, 42, 3, 34, 22], ⟨146, true, (721/6250)⟩⟩, ⟨.polynomial 10, [71, 29, 2, 46, 66, 35, 15], ⟨56, true, (122083/1000000)⟩⟩, ⟨.polynomial 11, [59, 4, 32], ⟨15, true, (288863/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (288863/1000000)⟩⟩, ⟨.polynomial 13, [39], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 14, [45], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [29, 48, 66, 68, 63, 10, 39], ⟨567, true, (101939/1000000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨56, true, (122083/1000000)⟩, ⟨146, true, (721/6250)⟩, ⟨126, true, (721/6250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [30, 49, 67, 69, 9, 44, 38], ⟨167, true, (115043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [30, 13, 6, 70, 67, 49, 40], ⟨468, true, (58459/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [29, 39, 11, 66, 31, 30], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [30, 40, 12, 67, 29, 28], ⟨78, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [31, 41, 13, 68, 78, 56, 11], ⟨267, true, (1923/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [32, 42, 14, 69, 76, 56, 55], ⟨347, true, (190133/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [33, 43, 15, 70, 9, 25], ⟨137, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 40, 67, 68, 85, 64, 63], ⟨236, true, (29129/250000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (29129/250000)⟩, ⟨137, false, (23551/40000)⟩, ⟨347, true, (190133/1000000)⟩, ⟨267, true, (1923/20000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨468, true, (58459/500000)⟩, ⟨167, true, (115043/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [32, 20, 60, 0, 83, 11, 12], ⟨16, true, (73749/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [33, 21, 61, 1, 82, 77, 73], ⟨67, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 16, 55, 59, 88, 87, 85], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [30, 48, 55, 22, 35, 34], ⟨237, false, (327399/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 11, 55, 57, 62, 6], ⟨346, true, (98991/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 12, 56, 58, 60, 24], ⟨356, true, (17107/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [7, 13, 57, 59, 65, 56, 54], ⟨456, true, (6417/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [32, 52, 53, 55, 92, 91, 90], ⟨27, true, (17127/125000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (17127/125000)⟩, ⟨456, true, (6417/50000)⟩, ⟨356, true, (17107/125000)⟩, ⟨346, true, (98991/1000000)⟩, ⟨237, false, (327399/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨67, true, (28993/250000)⟩, ⟨16, true, (73749/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨27, true, (17127/125000)⟩, ⟨456, true, (6417/50000)⟩, ⟨356, true, (17107/125000)⟩, ⟨346, true, (98991/1000000)⟩, ⟨237, false, (327399/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨67, true, (28993/250000)⟩, ⟨16, true, (73749/500000)⟩, ⟨236, true, (29129/250000)⟩, ⟨267, true, (1923/20000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨468, true, (58459/500000)⟩, ⟨167, true, (115043/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨145, false, (17677471/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13697529/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (4443808360891/15687500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 32, 33, 35, 38, 40, 43, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 61, 63, 64, 66, 67, 68, 69, 72, 76, 78, 80, 83, 86, 87, 91, 93, 94] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [21, 32, 33, 35, 51, 50, 17], ⟨37, true, (64973/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [21, 29, 31, 15, 19, 8, 48], ⟨17, true, (66233/500000)⟩⟩, ⟨.polynomial 15, [55, 25], ⟨25, true, (87459/500000)⟩⟩, ⟨.polynomial 16, [8, 52, 47], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 17, [53, 50, 16], ⟨48, true, (151459/500000)⟩⟩, ⟨.polynomial 18, [53, 3, 37], ⟨15, true, (159233/500000)⟩⟩, ⟨.polynomial 19, [14, 15, 43], ⟨237, true, (152833/500000)⟩⟩, ⟨.polynomial 20, [51, 50, 8], ⟨245, true, (15717/50000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (15717/50000)⟩, ⟨237, true, (152833/500000)⟩, ⟨15, true, (159233/500000)⟩, ⟨48, true, (151459/500000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨17, true, (66233/500000)⟩, ⟨37, true, (64973/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 21, [46, 45, 21], ⟨137, true, (301043/1000000)⟩⟩, ⟨.polynomial 22, [59, 47, 26, 11, 31], ⟨36, true, (101303/1000000)⟩⟩, ⟨.polynomial 23, [51, 44, 50, 46, 25], ⟨148, true, (108739/500000)⟩⟩, ⟨.polynomial 24, [61, 47, 5, 53, 33], ⟨45, true, (53369/250000)⟩⟩, ⟨.polynomial 25, [29, 44, 6, 3, 34], ⟨17, true, (14003/100000)⟩⟩, ⟨.polynomial 8, [52, 18, 7, 21, 30, 56, 39], ⟨126, true, (165617/1000000)⟩⟩, ⟨.polynomial 26, [2, 52, 15, 31, 63, 53, 30], ⟨56, true, (168471/1000000)⟩⟩, ⟨.polynomial 9, [54, 64, 9, 18, 32, 16, 41], ⟨146, true, (1519/10000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (1519/10000)⟩, ⟨56, true, (168471/1000000)⟩, ⟨126, true, (165617/1000000)⟩, ⟨17, true, (14003/100000)⟩, ⟨45, true, (53369/250000)⟩, ⟨148, true, (108739/500000)⟩, ⟨36, true, (101303/1000000)⟩, ⟨137, true, (301043/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 27, [6, 65, 19], ⟨34, true, (146647/500000)⟩⟩, ⟨.polynomial 11, [65, 4, 49], ⟨15, true, (32603/100000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (32603/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [46, 22, 68, 9, 6, 10, 52], ⟨167, true, (1907/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 22, 5, 10, 15, 60, 54], ⟨468, true, (7861/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [46, 53, 8, 69, 26, 64, 7], ⟨267, true, (106613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [47, 54, 9, 70, 5, 64, 63], ⟨347, true, (38309/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [48, 55, 10, 71, 4, 45], ⟨137, false, (583537/1000000)⟩⟩]
def state6 : List Endpoint := [⟨137, false, (583537/1000000)⟩, ⟨347, true, (38309/200000)⟩, ⟨267, true, (106613/1000000)⟩, ⟨468, true, (7861/62500)⟩, ⟨167, true, (1907/15625)⟩, ⟨13, true, (32603/100000)⟩, ⟨15, true, (32603/100000)⟩, ⟨34, true, (146647/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [49, 56, 11, 72, 19, 58, 13], ⟨478, true, (3503/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [35, 54, 71, 31, 79, 18, 70], ⟨236, true, (119887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [50, 28, 69, 0, 26, 25, 74], ⟨67, true, (129637/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [31, 64, 5, 1, 19, 69, 62], ⟨456, true, (129403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 12, 66, 31, 82, 24, 80], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [51, 61, 20, 48, 10, 11], ⟨17, true, (36643/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 67, 68, 71, 7], ⟨346, true, (20021/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 11, 68, 69, 70, 50], ⟨356, true, (27617/200000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (27617/200000)⟩, ⟨346, true, (20021/200000)⟩, ⟨17, true, (36643/250000)⟩, ⟨26, true, (60043/500000)⟩, ⟨456, true, (129403/1000000)⟩, ⟨67, true, (129637/1000000)⟩, ⟨236, true, (119887/1000000)⟩, ⟨478, true, (3503/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨356, true, (27617/200000)⟩, ⟨346, true, (20021/200000)⟩, ⟨17, true, (36643/250000)⟩, ⟨26, true, (60043/500000)⟩, ⟨456, true, (129403/1000000)⟩, ⟨67, true, (129637/1000000)⟩, ⟨236, true, (119887/1000000)⟩, ⟨478, true, (3503/25000)⟩, ⟨267, true, (106613/1000000)⟩, ⟨468, true, (7861/62500)⟩, ⟨167, true, (1907/15625)⟩, ⟨13, true, (32603/100000)⟩, ⟨34, true, (146647/500000)⟩, ⟨148, true, (108739/500000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨237, false, (327399/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17677471/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13697529/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 21, 28, 29, 36, 42, 43, 48, 51, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 86] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 30, 31, 33, 14, 15, 48], ⟨27, true, (141183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 31, 32, 34, 13, 48, 12], ⟨37, true, (168857/500000)⟩⟩, ⟨.polynomial 15, [16, 25], ⟨25, true, (189959/1000000)⟩⟩, ⟨.polynomial 16, [6, 49, 45], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 17, [50, 48, 13], ⟨48, true, (9743/31250)⟩⟩, ⟨.polynomial 18, [50, 7, 35], ⟨15, true, (83143/250000)⟩⟩, ⟨.polynomial 19, [12, 14, 41], ⟨237, true, (639/2000)⟩⟩, ⟨.polynomial 20, [49, 48, 11], ⟨245, true, (315403/1000000)⟩⟩]
def state8 : List Endpoint := [⟨245, true, (315403/1000000)⟩, ⟨237, true, (639/2000)⟩, ⟨15, true, (83143/250000)⟩, ⟨48, true, (9743/31250)⟩, ⟨24, true, (153043/500000)⟩, ⟨25, true, (189959/1000000)⟩, ⟨37, true, (168857/500000)⟩, ⟨27, true, (141183/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [44, 43, 18], ⟨137, true, (19253/62500)⟩⟩, ⟨.polynomial 22, [56, 45, 20, 9, 31], ⟨36, true, (26891/250000)⟩⟩, ⟨.polynomial 25, [21, 40, 4, 1, 32], ⟨17, true, (151477/1000000)⟩⟩, ⟨.polynomial 8, [48, 14, 5, 17, 22, 52, 37], ⟨126, true, (35033/200000)⟩⟩, ⟨.polynomial 9, [49, 58, 6, 13, 23, 16, 38], ⟨146, true, (159753/1000000)⟩⟩, ⟨.polynomial 27, [3, 59, 14], ⟨34, true, (300669/1000000)⟩⟩, ⟨.polynomial 11, [59, 3, 44], ⟨15, true, (337477/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (337477/1000000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (337477/1000000)⟩, ⟨15, true, (337477/1000000)⟩, ⟨34, true, (300669/1000000)⟩, ⟨146, true, (159753/1000000)⟩, ⟨126, true, (35033/200000)⟩, ⟨17, true, (151477/1000000)⟩, ⟨36, true, (26891/250000)⟩, ⟨137, true, (19253/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [43, 17, 62, 6, 5, 7, 47], ⟨167, true, (62143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [35, 52, 22, 7, 12, 55, 24], ⟨468, true, (8011/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [43, 48, 7, 63, 21, 59, 6], ⟨267, true, (54197/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [44, 49, 8, 64, 5, 59, 58], ⟨347, true, (38517/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [45, 50, 9, 65, 4, 42], ⟨137, false, (145481/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [46, 51, 10, 66, 16, 53, 34], ⟨478, true, (17671/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [39, 50, 66, 27, 71, 15, 65], ⟨236, true, (30409/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [47, 23, 64, 0, 22, 21, 68], ⟨67, true, (6603/50000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (6603/50000)⟩, ⟨236, true, (30409/250000)⟩, ⟨478, true, (17671/125000)⟩, ⟨137, false, (145481/250000)⟩, ⟨347, true, (38517/200000)⟩, ⟨267, true, (54197/500000)⟩, ⟨468, true, (8011/62500)⟩, ⟨167, true, (62143/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [40, 59, 5, 1, 16, 64, 57], ⟨456, true, (129637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 12, 61, 26, 74, 21, 73], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [48, 56, 17, 46, 10, 11], ⟨17, true, (30883/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 62, 63, 66, 7], ⟨346, true, (25137/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 11, 63, 64, 65, 48], ⟨356, true, (34617/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 59, 60, 62, 25, 26, 77], ⟨27, true, (9011/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 60, 61, 63, 16, 77, 14], ⟨37, true, (10767/31250)⟩⟩, ⟨.polynomial 15, [27, 54], ⟨25, true, (191899/1000000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (191899/1000000)⟩, ⟨37, true, (10767/31250)⟩, ⟨27, true, (9011/62500)⟩, ⟨356, true, (34617/250000)⟩, ⟨346, true, (25137/250000)⟩, ⟨17, true, (30883/200000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (129637/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨25, true, (191899/1000000)⟩, ⟨37, true, (10767/31250)⟩, ⟨27, true, (9011/62500)⟩, ⟨356, true, (34617/250000)⟩, ⟨346, true, (25137/250000)⟩, ⟨17, true, (30883/200000)⟩, ⟨26, true, (24097/200000)⟩, ⟨456, true, (129637/1000000)⟩, ⟨67, true, (6603/50000)⟩, ⟨236, true, (30409/250000)⟩, ⟨478, true, (17671/125000)⟩, ⟨267, true, (54197/500000)⟩, ⟨468, true, (8011/62500)⟩, ⟨167, true, (62143/500000)⟩, ⟨13, true, (337477/1000000)⟩, ⟨148, true, (108739/500000)⟩, ⟨237, false, (327399/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17677471/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13697529/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [6, 46, 42], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 17, [47, 45, 13], ⟨48, true, (4909/15625)⟩⟩, ⟨.polynomial 18, [47, 7, 32], ⟨15, true, (68083/200000)⟩⟩, ⟨.polynomial 19, [12, 14, 38], ⟨237, true, (32303/100000)⟩⟩, ⟨.polynomial 20, [46, 45, 11], ⟨245, true, (315637/1000000)⟩⟩, ⟨.polynomial 21, [41, 40, 18], ⟨137, true, (155143/500000)⟩⟩, ⟨.polynomial 22, [53, 42, 20, 9, 28], ⟨36, true, (54757/500000)⟩⟩, ⟨.polynomial 25, [21, 37, 4, 1, 29], ⟨17, true, (156317/1000000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (156317/1000000)⟩, ⟨36, true, (54757/500000)⟩, ⟨137, true, (155143/500000)⟩, ⟨245, true, (315637/1000000)⟩, ⟨237, true, (32303/100000)⟩, ⟨15, true, (68083/200000)⟩, ⟨48, true, (4909/15625)⟩, ⟨24, true, (61297/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [45, 14, 5, 17, 22, 49, 34], ⟨126, true, (11153/62500)⟩⟩, ⟨.polynomial 9, [46, 55, 6, 13, 23, 16, 35], ⟨146, true, (162601/1000000)⟩⟩, ⟨.polynomial 27, [3, 56, 14], ⟨34, true, (151531/500000)⟩⟩, ⟨.polynomial 11, [56, 3, 41], ⟨15, true, (342317/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (342317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [40, 17, 59, 6, 5, 7, 44], ⟨167, true, (125159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [32, 49, 22, 7, 12, 52, 24], ⟨468, true, (64401/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 45, 7, 60, 21, 56, 6], ⟨267, true, (108913/1000000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (108913/1000000)⟩, ⟨468, true, (64401/500000)⟩, ⟨167, true, (125159/1000000)⟩, ⟨13, true, (342317/1000000)⟩, ⟨15, true, (342317/1000000)⟩, ⟨34, true, (151531/500000)⟩, ⟨146, true, (162601/1000000)⟩, ⟨126, true, (11153/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 46, 8, 61, 5, 56, 55], ⟨347, true, (96461/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [42, 47, 9, 62, 4, 39], ⟨137, false, (290621/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [43, 48, 10, 63, 16, 50, 33], ⟨478, true, (70853/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [36, 47, 63, 27, 68, 15, 62], ⟨236, true, (61041/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [44, 23, 61, 0, 22, 21, 65], ⟨67, true, (66739/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [37, 56, 5, 1, 16, 61, 54], ⟨456, true, (64847/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [41, 12, 58, 26, 71, 21, 70], ⟨26, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [45, 53, 17, 43, 10, 11], ⟨17, true, (2461/15625)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (2461/15625)⟩, ⟨26, true, (15067/125000)⟩, ⟨456, true, (64847/500000)⟩, ⟨67, true, (66739/500000)⟩, ⟨236, true, (61041/500000)⟩, ⟨478, true, (70853/500000)⟩, ⟨137, false, (290621/500000)⟩, ⟨347, true, (96461/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 59, 60, 63, 7], ⟨346, true, (1259/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 11, 60, 61, 62, 45], ⟨356, true, (13863/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [47, 56, 57, 59, 25, 26, 74], ⟨27, true, (72281/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 57, 58, 60, 16, 74, 14], ⟨37, true, (69389/200000)⟩⟩, ⟨.polynomial 15, [27, 51], ⟨25, true, (192149/1000000)⟩⟩, ⟨.polynomial 16, [6, 75, 71], ⟨24, true, (38317/125000)⟩⟩, ⟨.polynomial 17, [76, 74, 15], ⟨48, true, (157401/500000)⟩⟩, ⟨.polynomial 18, [76, 7, 61], ⟨15, true, (21469/62500)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (21469/62500)⟩, ⟨48, true, (157401/500000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨37, true, (69389/200000)⟩, ⟨27, true, (72281/500000)⟩, ⟨356, true, (13863/100000)⟩, ⟨346, true, (1259/12500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 19, [12, 16, 67], ⟨237, true, (64799/200000)⟩⟩, ⟨.polynomial 20, [75, 74, 11], ⟨245, true, (157847/500000)⟩⟩, ⟨.polynomial 21, [70, 69, 20], ⟨137, true, (311159/1000000)⟩⟩, ⟨.polynomial 22, [82, 71, 22, 9, 57], ⟨36, true, (55171/500000)⟩⟩, ⟨.polynomial 25, [23, 66, 4, 1, 58], ⟨17, true, (79133/500000)⟩⟩, ⟨.polynomial 8, [74, 14, 5, 17, 24, 78, 63], ⟨126, true, (35921/200000)⟩⟩, ⟨.polynomial 9, [75, 84, 6, 13, 25, 16, 64], ⟨146, true, (163761/1000000)⟩⟩, ⟨.polynomial 27, [3, 85, 14], ⟨34, true, (152031/500000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (152031/500000)⟩, ⟨146, true, (163761/1000000)⟩, ⟨126, true, (35921/200000)⟩, ⟨17, true, (79133/500000)⟩, ⟨36, true, (55171/500000)⟩, ⟨137, true, (311159/1000000)⟩, ⟨245, true, (157847/500000)⟩, ⟨237, true, (64799/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨34, true, (152031/500000)⟩, ⟨146, true, (163761/1000000)⟩, ⟨126, true, (35921/200000)⟩, ⟨17, true, (79133/500000)⟩, ⟨36, true, (55171/500000)⟩, ⟨137, true, (311159/1000000)⟩, ⟨245, true, (157847/500000)⟩, ⟨237, true, (64799/200000)⟩, ⟨48, true, (157401/500000)⟩, ⟨24, true, (38317/125000)⟩, ⟨25, true, (192149/1000000)⟩, ⟨37, true, (69389/200000)⟩, ⟨27, true, (72281/500000)⟩, ⟨356, true, (13863/100000)⟩, ⟨346, true, (1259/12500)⟩, ⟨26, true, (15067/125000)⟩, ⟨67, true, (66739/500000)⟩, ⟨478, true, (70853/500000)⟩, ⟨148, true, (108739/500000)⟩, ⟨237, false, (327399/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17677471/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13697529/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [48, 3, 33], ⟨15, true, (172133/500000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (172133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [32, 16, 51, 6, 5, 7, 36], ⟨167, true, (31377/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [24, 41, 19, 7, 11, 44, 20], ⟨468, true, (128989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [32, 37, 7, 52, 19, 48, 6], ⟨267, true, (109083/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [33, 38, 8, 53, 5, 48, 47], ⟨347, true, (193063/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [34, 39, 9, 54, 4, 31], ⟨137, false, (72621/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [35, 40, 10, 55, 15, 42, 25], ⟨478, true, (70897/500000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (70897/500000)⟩, ⟨137, false, (72621/125000)⟩, ⟨347, true, (193063/1000000)⟩, ⟨267, true, (109083/1000000)⟩, ⟨468, true, (128989/1000000)⟩, ⟨167, true, (31377/250000)⟩, ⟨13, true, (172133/500000)⟩, ⟨15, true, (172133/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [28, 39, 55, 24, 60, 15, 54], ⟨236, true, (30551/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [36, 22, 53, 0, 21, 20, 57], ⟨67, true, (133857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [29, 48, 5, 1, 16, 53, 46], ⟨456, true, (12971/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [33, 12, 50, 25, 63, 20, 62], ⟨26, true, (120543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [37, 45, 17, 35, 10, 11], ⟨17, true, (19843/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 10, 51, 52, 55, 7], ⟨346, true, (10079/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 11, 52, 53, 54, 37], ⟨356, true, (27739/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [39, 48, 49, 51, 24, 25, 66], ⟨27, true, (36153/250000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (36153/250000)⟩, ⟨356, true, (27739/200000)⟩, ⟨346, true, (10079/100000)⟩, ⟨17, true, (19843/125000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨456, true, (12971/100000)⟩, ⟨67, true, (133857/1000000)⟩, ⟨236, true, (30551/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 49, 50, 52, 16, 66, 14], ⟨37, true, (347937/1000000)⟩⟩, ⟨.polynomial 15, [26, 43], ⟨25, true, (192181/1000000)⟩⟩, ⟨.polynomial 16, [6, 67, 63], ⟨24, true, (306543/1000000)⟩⟩, ⟨.polynomial 17, [68, 66, 15], ⟨48, true, (314989/1000000)⟩⟩, ⟨.polynomial 18, [68, 7, 53], ⟨15, true, (43093/125000)⟩⟩, ⟨.polynomial 19, [12, 16, 59], ⟨237, true, (324287/1000000)⟩⟩, ⟨.polynomial 21, [61, 60, 19], ⟨137, true, (77877/250000)⟩⟩, ⟨.polynomial 28, [21, 61, 6, 62, 16], ⟨36, true, (55403/500000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (55403/500000)⟩, ⟨137, true, (77877/250000)⟩, ⟨237, true, (324287/1000000)⟩, ⟨15, true, (43093/125000)⟩, ⟨48, true, (314989/1000000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨37, true, (347937/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [22, 57, 3, 1, 49], ⟨17, true, (159051/1000000)⟩⟩, ⟨.polynomial 8, [65, 13, 4, 16, 23, 69, 54], ⟨126, true, (90019/500000)⟩⟩, ⟨.polynomial 9, [66, 75, 5, 12, 24, 15, 55], ⟨146, true, (82113/500000)⟩⟩, ⟨.polynomial 27, [3, 76, 13], ⟨34, true, (76149/250000)⟩⟩, ⟨.polynomial 11, [76, 3, 61], ⟨15, true, (345051/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (345051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [60, 16, 79, 6, 5, 7, 64], ⟨167, true, (7853/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [52, 69, 21, 7, 11, 72, 23], ⟨468, true, (64529/500000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (64529/500000)⟩, ⟨167, true, (7853/62500)⟩, ⟨13, true, (345051/1000000)⟩, ⟨15, true, (345051/1000000)⟩, ⟨34, true, (76149/250000)⟩, ⟨146, true, (82113/500000)⟩, ⟨126, true, (90019/500000)⟩, ⟨17, true, (159051/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨468, true, (64529/500000)⟩, ⟨167, true, (7853/62500)⟩, ⟨13, true, (345051/1000000)⟩, ⟨15, true, (345051/1000000)⟩, ⟨34, true, (76149/250000)⟩, ⟨146, true, (82113/500000)⟩, ⟨126, true, (90019/500000)⟩, ⟨17, true, (159051/1000000)⟩, ⟨137, true, (77877/250000)⟩, ⟨237, true, (324287/1000000)⟩, ⟨48, true, (314989/1000000)⟩, ⟨24, true, (306543/1000000)⟩, ⟨25, true, (192181/1000000)⟩, ⟨37, true, (347937/1000000)⟩, ⟨27, true, (36153/250000)⟩, ⟨356, true, (27739/200000)⟩, ⟨346, true, (10079/100000)⟩, ⟨26, true, (120543/1000000)⟩, ⟨67, true, (133857/1000000)⟩, ⟨148, true, (108739/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17677471/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13697529/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 22, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [28, 33, 7, 48, 17, 44, 6], ⟨267, true, (21829/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [29, 34, 8, 49, 5, 44, 43], ⟨347, true, (96569/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [30, 35, 9, 50, 4, 27], ⟨137, false, (580857/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [31, 36, 10, 51, 13, 38, 22], ⟨478, true, (141821/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [24, 35, 51, 22, 56, 13, 50], ⟨236, true, (122241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [32, 20, 49, 0, 19, 18, 53], ⟨67, true, (133993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [28, 11, 45, 22, 58, 17, 57], ⟨26, true, (3767/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [32, 40, 15, 30, 9, 10], ⟨17, true, (159243/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (159243/1000000)⟩, ⟨26, true, (3767/31250)⟩, ⟨67, true, (133993/1000000)⟩, ⟨236, true, (122241/1000000)⟩, ⟨478, true, (141821/1000000)⟩, ⟨137, false, (580857/1000000)⟩, ⟨347, true, (96569/500000)⟩, ⟨267, true, (21829/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 9, 46, 47, 50, 6], ⟨346, true, (50411/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 10, 47, 48, 49, 32], ⟨356, true, (69361/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [34, 43, 44, 46, 21, 22, 61], ⟨27, true, (72309/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 44, 45, 47, 15, 61, 13], ⟨37, true, (43553/125000)⟩⟩, ⟨.polynomial 15, [23, 38], ⟨25, true, (96093/500000)⟩⟩, ⟨.polynomial 16, [6, 62, 58], ⟨24, true, (19159/62500)⟩⟩, ⟨.polynomial 17, [63, 61, 14], ⟨48, true, (157529/500000)⟩⟩, ⟨.polynomial 18, [63, 7, 48], ⟨15, true, (345243/1000000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (345243/1000000)⟩, ⟨48, true, (157529/500000)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩, ⟨37, true, (43553/125000)⟩, ⟨27, true, (72309/500000)⟩, ⟨356, true, (69361/500000)⟩, ⟨346, true, (50411/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [11, 15, 54], ⟨237, true, (162193/500000)⟩⟩, ⟨.polynomial 21, [56, 55, 18], ⟨137, true, (9739/31250)⟩⟩, ⟨.polynomial 28, [20, 56, 6, 57, 15], ⟨36, true, (111031/1000000)⟩⟩, ⟨.polynomial 25, [21, 52, 3, 1, 44], ⟨17, true, (79683/500000)⟩⟩, ⟨.polynomial 8, [60, 13, 4, 15, 22, 64, 49], ⟨126, true, (90103/500000)⟩⟩, ⟨.polynomial 27, [2, 70, 12], ⟨34, true, (304853/1000000)⟩⟩, ⟨.polynomial 11, [70, 2, 55], ⟨15, true, (172683/500000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (172683/500000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (172683/500000)⟩, ⟨15, true, (172683/500000)⟩, ⟨34, true, (304853/1000000)⟩, ⟨126, true, (90103/500000)⟩, ⟨17, true, (79683/500000)⟩, ⟨36, true, (111031/1000000)⟩, ⟨137, true, (9739/31250)⟩, ⟨237, true, (162193/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [54, 15, 73, 5, 4, 6, 58], ⟨167, true, (25141/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 63, 19, 6, 10, 66, 21], ⟨468, true, (64543/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 59, 6, 74, 19, 70, 5], ⟨267, true, (109169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [55, 60, 7, 75, 5, 70, 69], ⟨347, true, (96587/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [56, 61, 8, 76, 4, 53], ⟨137, false, (580813/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 62, 9, 77, 14, 64, 48], ⟨478, true, (14183/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [50, 61, 77, 24, 82, 13, 76], ⟨236, true, (61127/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [58, 21, 75, 0, 20, 19, 79], ⟨67, true, (16757/125000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (16757/125000)⟩, ⟨236, true, (61127/500000)⟩, ⟨478, true, (14183/100000)⟩, ⟨137, false, (580813/1000000)⟩, ⟨347, true, (96587/500000)⟩, ⟨267, true, (109169/1000000)⟩, ⟨468, true, (64543/500000)⟩, ⟨167, true, (25141/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨67, true, (16757/125000)⟩, ⟨236, true, (61127/500000)⟩, ⟨478, true, (14183/100000)⟩, ⟨137, false, (580813/1000000)⟩, ⟨347, true, (96587/500000)⟩, ⟨267, true, (109169/1000000)⟩, ⟨468, true, (64543/500000)⟩, ⟨167, true, (25141/200000)⟩, ⟨13, true, (172683/500000)⟩, ⟨15, true, (172683/500000)⟩, ⟨34, true, (304853/1000000)⟩, ⟨137, true, (9739/31250)⟩, ⟨24, true, (19159/62500)⟩, ⟨25, true, (96093/500000)⟩, ⟨148, true, (108739/500000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17677471/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13697529/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 18, 19, 51, 52, 53, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [19, 25, 11, 17, 8, 9], ⟨17, true, (159443/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 8, 31, 32, 35, 5], ⟨346, true, (20167/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 9, 32, 33, 34, 19], ⟨356, true, (34683/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 28, 29, 31, 15, 16, 45], ⟨27, true, (144619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 29, 30, 32, 14, 45, 12], ⟨37, true, (348649/1000000)⟩⟩, ⟨.polynomial 17, [45, 43, 11], ⟨48, true, (157543/500000)⟩⟩, ⟨.polynomial 18, [45, 5, 31], ⟨15, true, (345443/1000000)⟩⟩, ⟨.polynomial 19, [8, 12, 37], ⟨237, true, (324423/1000000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (324423/1000000)⟩, ⟨15, true, (345443/1000000)⟩, ⟨48, true, (157543/500000)⟩, ⟨37, true, (348649/1000000)⟩, ⟨27, true, (144619/1000000)⟩, ⟨356, true, (34683/250000)⟩, ⟨346, true, (20167/200000)⟩, ⟨17, true, (159443/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [39, 38, 15], ⟨137, true, (62341/200000)⟩⟩, ⟨.polynomial 28, [17, 39, 4, 40, 12], ⟨36, true, (889/8000)⟩⟩, ⟨.polynomial 25, [18, 35, 3, 1, 29], ⟨17, true, (159493/1000000)⟩⟩, ⟨.polynomial 27, [1, 51, 9], ⟨34, true, (953/3125)⟩⟩, ⟨.polynomial 11, [51, 1, 37], ⟨15, true, (345493/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (345493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [36, 12, 54, 4, 3, 5, 40], ⟨167, true, (3929/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [31, 45, 15, 5, 9, 48, 17], ⟨468, true, (64549/500000)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (64549/500000)⟩, ⟨167, true, (3929/31250)⟩, ⟨13, true, (345493/1000000)⟩, ⟨15, true, (345493/1000000)⟩, ⟨34, true, (953/3125)⟩, ⟨17, true, (159493/1000000)⟩, ⟨36, true, (889/8000)⟩, ⟨137, true, (62341/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [37, 41, 5, 55, 4, 51, 50], ⟨347, true, (193189/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [38, 42, 6, 56, 3, 36], ⟨137, false, (116159/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [39, 43, 7, 57, 12, 45, 32], ⟨478, true, (70917/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [34, 42, 57, 19, 62, 11, 56], ⟨236, true, (61129/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [40, 17, 56, 0, 16, 15, 59], ⟨67, true, (26817/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [40, 46, 12, 38, 7, 8], ⟨17, true, (6381/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 7, 52, 53, 56, 5], ⟨346, true, (100841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 48, 49, 51, 11, 64, 9], ⟨37, true, (348741/1000000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (348741/1000000)⟩, ⟨346, true, (100841/1000000)⟩, ⟨17, true, (6381/40000)⟩, ⟨67, true, (26817/200000)⟩, ⟨236, true, (61129/500000)⟩, ⟨478, true, (70917/500000)⟩, ⟨137, false, (116159/200000)⟩, ⟨347, true, (193189/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨37, true, (348741/1000000)⟩, ⟨346, true, (100841/1000000)⟩, ⟨17, true, (6381/40000)⟩, ⟨67, true, (26817/200000)⟩, ⟨478, true, (70917/500000)⟩, ⟨137, false, (116159/200000)⟩, ⟨468, true, (64549/500000)⟩, ⟨167, true, (3929/31250)⟩, ⟨13, true, (345493/1000000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (17677471/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13697529/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 5, 6, 8, 9, 10, 40, 41, 42, 43, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 17, [28, 26, 6], ⟨48, true, (157549/500000)⟩⟩, ⟨.polynomial 18, [28, 3, 17], ⟨15, true, (13821/40000)⟩⟩, ⟨.polynomial 21, [23, 22, 9], ⟨137, true, (19483/62500)⟩⟩, ⟨.polynomial 28, [11, 23, 3, 24, 8], ⟨36, true, (27791/250000)⟩⟩, ⟨.polynomial 25, [12, 20, 2, 1, 16], ⟨17, true, (31909/200000)⟩⟩, ⟨.polynomial 27, [1, 33, 6], ⟨34, true, (61001/200000)⟩⟩, ⟨.polynomial 11, [33, 1, 22], ⟨15, true, (69109/200000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (69109/200000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (69109/200000)⟩, ⟨15, true, (69109/200000)⟩, ⟨34, true, (61001/200000)⟩, ⟨17, true, (31909/200000)⟩, ⟨36, true, (27791/250000)⟩, ⟨137, true, (19483/62500)⟩, ⟨15, true, (13821/40000)⟩, ⟨48, true, (157549/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [22, 9, 36, 4, 3, 5, 25], ⟨167, true, (125737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 29, 12, 5, 8, 32, 13], ⟨468, true, (129103/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [23, 26, 5, 37, 4, 35, 34], ⟨347, true, (48299/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [24, 27, 6, 38, 3, 23], ⟨137, false, (580787/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [24, 28, 9, 22, 4, 5], ⟨17, true, (79779/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 4, 33, 34, 37, 2], ⟨346, true, (100843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [25, 30, 31, 32, 8, 43, 6], ⟨37, true, (17439/50000)⟩⟩, ⟨.polynomial 17, [43, 41, 5], ⟨48, true, (315103/1000000)⟩⟩]
def state29 : List Endpoint := [⟨48, true, (315103/1000000)⟩, ⟨37, true, (17439/50000)⟩, ⟨346, true, (100843/1000000)⟩, ⟨17, true, (79779/500000)⟩, ⟨137, false, (580787/1000000)⟩, ⟨347, true, (48299/250000)⟩, ⟨468, true, (129103/1000000)⟩, ⟨167, true, (125737/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [43, 3, 32], ⟨15, true, (172779/500000)⟩⟩, ⟨.polynomial 21, [38, 37, 8], ⟨137, true, (311737/1000000)⟩⟩, ⟨.polynomial 28, [10, 38, 3, 39, 6], ⟨36, true, (5559/50000)⟩⟩, ⟨.polynomial 25, [11, 35, 2, 1, 31], ⟨17, true, (79783/500000)⟩⟩, ⟨.polynomial 11, [47, 0, 36], ⟨15, true, (172783/500000)⟩⟩, ⟨.polynomial 12, [0], ⟨13, true, (172783/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [36, 8, 50, 3, 1, 44, 41], ⟨156, true, (33383/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [35, 39, 5, 33, 1, 2], ⟨17, true, (159571/1000000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (159571/1000000)⟩, ⟨156, true, (33383/100000)⟩, ⟨13, true, (172783/500000)⟩, ⟨15, true, (172783/500000)⟩, ⟨17, true, (79783/500000)⟩, ⟨36, true, (5559/50000)⟩, ⟨137, true, (311737/1000000)⟩, ⟨15, true, (172779/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-172783/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-315103/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-33383/100000),[])]
def factor4 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-159571/1000000),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (172783/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((172783/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (315103/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((315103/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (33383/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((33383/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (159571/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((159571/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(15823/31250)), ((529671/1000000),(220/251)), ((212573/500000),(220/251)), ((529671/1000000),(220/251)), ((103553/200000),(220/251)), ((152221/500000),(713673/1000000)), ((43301/200000),(149047/250000)), ((211917/1000000),(161721/250000)), ((550851/1000000),(220/251)), ((702049/1000000),1), ((31/251),(561399/1000000)), ((31/251),(508989/1000000)), ((34591/50000),1)]

def cutGroup0 : List Cut := [⟨0,5,true,(103553/200000)⟩, ⟨1,3,true,(212573/500000)⟩, ⟨2,13,true,(34591/50000)⟩, ⟨3,7,false,(149047/250000)⟩, ⟨4,8,true,(211917/1000000)⟩, ⟨5,9,true,(550851/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  exact coordinate_bounds p hbox hs hstate30


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpm
