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

/-! The scalar contradiction of the BC/FS route Rpmmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpp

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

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
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 4, false, true⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,8,1) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨158, false, (6519046461/7875125000)⟩, ⟨459, false, (1301727731/2761000000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,9) true (1301727731/2761000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [[(-1,[25, 129]), (-1,[12, 259]), (1,[29, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(-1,[125, 267]), (-1,[256, 127]), (1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [[(-1,[256, 279]), (1,[257, 269]), (-1,[259, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(-1,[235, 157]), (1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(1,[125, 579]), (-1,[257, 159]), (-1,[259, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,7⟩
def clause : Clause := [[(-1,[123, 157]), (-1,[125, 137]), (1,[127, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,2,5,6,9⟩
def clause : Clause := [[(-1,[257, 679]), (-1,[267, 579]), (1,[279, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,5,6,7⟩
def clause : Clause := [[(-1,[259, 679]), (-1,[269, 579]), (1,[279, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 1 2 5 6 9
def clause : Clause := [[(-1,[256, 19]), (-1,[569, 12]), (-1,[269, 15]), (1,[259, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (-1,[125, 46]), (1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [[(-1,[135, 267]), (-1,[157, 236]), (-1,[137, 256]), (1,[357, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 4 2 5 1 6
def clause : Clause := [[(1,[125, 346]), (-1,[156, 234]), (-1,[126, 345]), (-1,[256, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 5 1 7
def clause : Clause := [[(-1,[125, 367]), (-1,[157, 236]), (1,[127, 356]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 5 1 9
def clause : Clause := [[(-1,[125, 679]), (-1,[159, 267]), (-1,[129, 567]), (1,[259, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (2,3,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (2,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,7) 6
def clause : Clause := [[(1,[257]), (-1,[256]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(-1,[245, 157]), (1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,2,1,7,8⟩
def clause : Clause := [[(1,[125, 578]), (-1,[257, 158]), (-1,[258, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,2,3,1,8⟩
def clause : Clause := [[(-1,[235, 158]), (-1,[125, 358]), (1,[258, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (-1,[256, 136]), (1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(1,[236, 167]), (-1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,5,7,8⟩
def clause : Clause := [[(-1,[256, 678]), (-1,[267, 568]), (1,[268, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,0,5,6,7⟩
def clause : Clause := [[(-1,[25, 267]), (1,[26, 257]), (-1,[27, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [[(-1,[235, 148]), (-1,[358, 124]), (1,[258, 134]), (-1,[238, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [[(-1,[256, 167]), (1,[126, 567]), (-1,[267, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 4 6 0 3 5 7
def clause : Clause := [[(1,[35, 467]), (-1,[357, 46]), (-1,[57, 346]), (-1,[37, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 5 1 2 6 7 9
def clause : Clause := [[(-1,[267, 159]), (-1,[679, 125]), (1,[279, 156]), (-1,[269, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 6 5 1 7 8
def clause : Clause := [[(-1,[157, 268]), (-1,[178, 256]), (1,[578, 126]), (-1,[158, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 6 4 5 1 7
def clause : Clause := [[(-1,[145, 267]), (-1,[157, 246]), (-1,[147, 256]), (1,[457, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(-1,[15]), (1,[16]), (-1,[56]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,0,2,5,7⟩
def clause : Clause := [[(1,[26, 567]), (-1,[56, 267]), (-1,[67, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,2,3,5,7⟩
def clause : Clause := [[(1,[236, 567]), (-1,[256, 367]), (-1,[267, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (1,[127, 579]), (-1,[279, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (1,[146, 25]), (-1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C130

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 47, 26], ⟨127, false, (465181/1000000)⟩⟩, ⟨.polynomial 1, [6, 49, 43], ⟨569, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [7, 42, 25], ⟨257, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [8, 50, 26], ⟨279, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [8, 37, 30], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [78, 54, 76, 60, 23], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [78, 50, 77, 52, 12], ⟨29, true, (108087/1000000)⟩⟩, ⟨.polynomial 6, [56, 50, 55, 52, 4], ⟨126, true, (129087/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (129087/1000000)⟩, ⟨29, true, (108087/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨357, false, (100899/200000)⟩, ⟨279, false, (380989/1000000)⟩, ⟨257, false, (566989/1000000)⟩, ⟨569, false, (566989/1000000)⟩, ⟨127, false, (465181/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [56, 48, 54, 51, 5], ⟨269, true, (129087/1000000)⟩⟩, ⟨.polynomial 8, [3, 44, 61, 45, 12], ⟨235, true, (21567/200000)⟩⟩, ⟨.polynomial 9, [0, 36, 57, 46, 16], ⟨357, true, (121631/500000)⟩⟩, ⟨.polynomial 10, [58, 36, 57, 37, 17], ⟨579, true, (108087/1000000)⟩⟩, ⟨.polynomial 11, [6, 38, 61, 45, 16], ⟨127, true, (58041/250000)⟩⟩, ⟨.polynomial 12, [79, 39, 74, 46, 8], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [64, 40, 61, 42, 13], ⟨457, true, (27889/250000)⟩⟩, ⟨.polynomial 14, [62, 35, 58, 3, 11], ⟨567, true, (11811/125000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (11811/125000)⟩, ⟨457, true, (27889/250000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨127, true, (58041/250000)⟩, ⟨579, true, (108087/1000000)⟩, ⟨357, true, (121631/500000)⟩, ⟨235, true, (21567/200000)⟩, ⟨269, true, (129087/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [9, 41, 76, 62, 28], ⟨129, true, (113023/1000000)⟩⟩, ⟨.polynomial 16, [63, 37, 8, 5, 15], ⟨279, true, (138441/1000000)⟩⟩, ⟨.polynomial 17, [66, 78, 42, 89, 9, 80, 23], ⟨16, true, (46887/500000)⟩⟩, ⟨.polynomial 18, [70, 0, 50, 89, 68, 83, 27], ⟨56, true, (120659/1000000)⟩⟩, ⟨.polynomial 19, [59, 12, 51, 74, 58, 68, 24], ⟨246, true, (2939/31250)⟩⟩, ⟨.polynomial 20, [57, 64, 47, 75, 54, 69, 16], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 21, [49, 78, 0, 61, 70, 60, 28], ⟨346, true, (108411/1000000)⟩⟩, ⟨.polynomial 22, [72, 55, 49, 77, 70, 57, 22], ⟨356, true, (213117/1000000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (213117/1000000)⟩, ⟨346, true, (108411/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨246, true, (2939/31250)⟩, ⟨56, true, (120659/1000000)⟩, ⟨16, true, (46887/500000)⟩, ⟨279, true, (138441/1000000)⟩, ⟨129, true, (113023/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [73, 88, 86, 3, 95, 54, 42], ⟨146, true, (72051/500000)⟩⟩, ⟨.polynomial 24, [74, 45, 50, 68, 8, 9, 30], ⟨167, true, (111383/1000000)⟩⟩, ⟨.polynomial 25, [96, 90, 5], ⟨24, true, (17503/62500)⟩⟩, ⟨.polynomial 26, [94, 91, 4], ⟨34, true, (294411/1000000)⟩⟩, ⟨.polynomial 27, [89, 14, 54], ⟨15, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [36, 75, 30], ⟨245, false, (163491/250000)⟩⟩, ⟨.polynomial 29, [78, 73, 14], ⟨257, true, (35061/125000)⟩⟩, ⟨.polynomial 30, [36, 13, 19], ⟨257, false, (506461/1000000)⟩⟩]
def state3 : List Endpoint := [⟨257, false, (506461/1000000)⟩, ⟨257, true, (35061/125000)⟩, ⟨245, false, (163491/250000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨34, true, (294411/1000000)⟩, ⟨24, true, (17503/62500)⟩, ⟨167, true, (111383/1000000)⟩, ⟨146, true, (72051/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨257, false, (506461/1000000)⟩, ⟨257, true, (35061/125000)⟩, ⟨245, false, (163491/250000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨34, true, (294411/1000000)⟩, ⟨24, true, (17503/62500)⟩, ⟨167, true, (111383/1000000)⟩, ⟨146, true, (72051/500000)⟩, ⟨356, true, (213117/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨246, true, (2939/31250)⟩, ⟨56, true, (120659/1000000)⟩, ⟨279, true, (138441/1000000)⟩, ⟨457, true, (27889/250000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨127, true, (58041/250000)⟩, ⟨579, true, (108087/1000000)⟩, ⟨357, true, (121631/500000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 17, 18, 19, 20, 21, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 58, 60, 61, 64, 66, 67, 68, 69, 70, 71, 73, 75, 78, 80, 81, 83, 84, 85, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 105] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [21, 17, 40], ⟨137, false, (540233/1000000)⟩⟩, ⟨.polynomial 32, [45, 44, 7], ⟨137, true, (297383/1000000)⟩⟩, ⟨.polynomial 33, [15, 43, 42], ⟨145, true, (74389/250000)⟩⟩, ⟨.polynomial 34, [60, 2], ⟨123, true, (131663/1000000)⟩⟩, ⟨.polynomial 35, [61, 4], ⟨235, true, (70437/500000)⟩⟩, ⟨.polynomial 36, [55, 5], ⟨258, true, (70437/500000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (288863/1000000)⟩⟩, ⟨.polynomial 38, [4], ⟨134, false, (175611/250000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (175611/250000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨258, true, (70437/500000)⟩, ⟨235, true, (70437/500000)⟩, ⟨123, true, (131663/1000000)⟩, ⟨145, true, (74389/250000)⟩, ⟨137, true, (297383/1000000)⟩, ⟨137, false, (540233/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [54], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [44, 19, 74, 79, 12, 63, 6], ⟨156, true, (1077/3125)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [45, 20, 75, 80, 73, 11, 23], ⟨567, true, (120771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [45, 64, 22, 81, 15, 69, 60], ⟨346, true, (62129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [45, 0, 77, 79, 26, 10, 53], ⟨167, true, (23497/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [45, 21, 24, 80, 77, 60, 55], ⟨468, true, (5529/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,8, true⟩, [42, 30, 73, 77, 43, 40], ⟨78, false, (14659/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 52, 75, 76, 87, 72, 71], ⟨236, true, (583/5000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (583/5000)⟩, ⟨78, false, (14659/20000)⟩, ⟨468, true, (5529/40000)⟩, ⟨167, true, (23497/200000)⟩, ⟨346, true, (62129/500000)⟩, ⟨567, true, (120771/1000000)⟩, ⟨156, true, (1077/3125)⟩, ⟨345, false, (153/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [39, 6, 25, 69, 74, 65, 64], ⟨346, true, (138257/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, false⟩, [40, 7, 26, 70, 69, 56], ⟨569, true, (74007/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,3, true⟩, [41, 58, 33, 19, 90, 50, 49], ⟨37, false, (696259/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,8, true⟩, [42, 59, 34, 20, 88, 48, 46], ⟨78, false, (727417/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [43, 60, 35, 21, 43], ⟨127, false, (463693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [44, 61, 36, 22, 16, 67], ⟨357, true, (124083/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [45, 62, 37, 23, 18, 43], ⟨137, false, (235421/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [46, 63, 38, 24, 78, 20], ⟨457, true, (117779/1000000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (117779/1000000)⟩, ⟨137, false, (235421/500000)⟩, ⟨357, true, (124083/500000)⟩, ⟨127, false, (463693/1000000)⟩, ⟨78, false, (727417/1000000)⟩, ⟨37, false, (696259/1000000)⟩, ⟨569, true, (74007/250000)⟩, ⟨346, true, (138257/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [47, 64, 39, 25, 76, 63], ⟨579, true, (108253/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [25, 14, 76, 78, 77, 37], ⟨269, true, (76429/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [48, 8, 0, 79, 48], ⟨569, false, (507131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 34, 71, 10, 99, 32, 98], ⟨26, true, (29441/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [49, 18, 72, 36, 96, 21], ⟨36, true, (31609/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [50, 19, 73, 37, 22, 32], ⟨16, true, (144231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [51, 70, 28, 8, 25, 53], ⟨257, false, (449361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [52, 71, 29, 9, 52], ⟨357, false, (15191/31250)⟩⟩]
def state7 : List Endpoint := [⟨357, false, (15191/31250)⟩, ⟨257, false, (449361/1000000)⟩, ⟨16, true, (144231/1000000)⟩, ⟨36, true, (31609/250000)⟩, ⟨26, true, (29441/250000)⟩, ⟨569, false, (507131/1000000)⟩, ⟨269, true, (76429/500000)⟩, ⟨579, true, (108253/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨357, false, (15191/31250)⟩, ⟨257, false, (449361/1000000)⟩, ⟨16, true, (144231/1000000)⟩, ⟨36, true, (31609/250000)⟩, ⟨26, true, (29441/250000)⟩, ⟨569, false, (507131/1000000)⟩, ⟨269, true, (76429/500000)⟩, ⟨579, true, (108253/1000000)⟩, ⟨457, true, (117779/1000000)⟩, ⟨137, false, (235421/500000)⟩, ⟨127, false, (463693/1000000)⟩, ⟨78, false, (727417/1000000)⟩, ⟨37, false, (696259/1000000)⟩, ⟨346, true, (138257/1000000)⟩, ⟨236, true, (583/5000)⟩, ⟨468, true, (5529/40000)⟩, ⟨167, true, (23497/200000)⟩, ⟨567, true, (120771/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (175611/250000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨258, true, (70437/500000)⟩, ⟨145, true, (74389/250000)⟩, ⟨245, false, (163491/250000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 21, 23, 24, 25, 26, 29, 34, 35, 41, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 94, 95, 97, 98, 100, 101, 103, 104] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [9, 16, 49, 50, 55, 22, 8], ⟨456, true, (154717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [28, 47, 48, 9, 24, 33], ⟨247, false, (69529/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [7, 44, 9, 19, 26, 4, 67], ⟨17, true, (69927/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [8, 45, 10, 20, 61, 9], ⟨279, true, (79949/500000)⟩⟩, ⟨.polynomial 40, [56, 32], ⟨158, true, (322933/1000000)⟩⟩, ⟨.polynomial 41, [8, 72, 18], ⟨34, true, (357693/1000000)⟩⟩, ⟨.polynomial 42, [73, 70, 21], ⟨48, true, (12969/40000)⟩⟩, ⟨.polynomial 43, [73, 4, 53], ⟨15, true, (162927/500000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (162927/500000)⟩, ⟨48, true, (12969/40000)⟩, ⟨34, true, (357693/1000000)⟩, ⟨158, true, (322933/1000000)⟩, ⟨279, true, (79949/500000)⟩, ⟨17, true, (69927/500000)⟩, ⟨247, false, (69529/100000)⟩, ⟨456, true, (154717/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [22, 65, 57], ⟨237, true, (1513/5000)⟩⟩, ⟨.polynomial 45, [68, 66, 26], ⟨257, true, (306771/1000000)⟩⟩, ⟨.polynomial 46, [60, 59, 26], ⟨137, true, (60697/200000)⟩⟩, ⟨.polynomial 47, [19, 58, 57], ⟨145, true, (303779/1000000)⟩⟩, ⟨.polynomial 7, [71, 8, 70, 69, 13], ⟨269, true, (176723/1000000)⟩⟩, ⟨.polynomial 48, [85, 2, 33, 4, 25], ⟨123, true, (166079/1000000)⟩⟩, ⟨.polynomial 8, [0, 65, 76, 66, 47], ⟨138, true, (53113/500000)⟩⟩, ⟨.polynomial 49, [70, 0, 68, 67, 34], ⟨358, true, (110559/1000000)⟩⟩]
def state9 : List Endpoint := [⟨358, true, (110559/1000000)⟩, ⟨138, true, (53113/500000)⟩, ⟨123, true, (166079/1000000)⟩, ⟨269, true, (176723/1000000)⟩, ⟨145, true, (303779/1000000)⟩, ⟨137, true, (60697/200000)⟩, ⟨257, true, (306771/1000000)⟩, ⟨237, true, (1513/5000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [85, 4, 8, 71, 45], ⟨45, true, (229491/1000000)⟩⟩, ⟨.polynomial 51, [78, 63, 7, 5, 48], ⟨457, true, (129401/1000000)⟩⟩, ⟨.polynomial 52, [8, 13, 39, 64, 49], ⟨578, true, (66991/500000)⟩⟩, ⟨.polynomial 10, [9, 64, 77, 65, 50], ⟨579, true, (27793/250000)⟩⟩, ⟨.polynomial 53, [40, 66, 12, 9, 49], ⟨17, true, (35869/250000)⟩⟩, ⟨.polynomial 11, [7, 67, 81, 10, 50], ⟨127, true, (128959/500000)⟩⟩, ⟨.polynomial 16, [80, 64, 9, 2, 27], ⟨279, true, (166009/1000000)⟩⟩, ⟨.polynomial 19, [78, 48, 11, 37, 77, 82, 52], ⟨246, true, (114357/1000000)⟩⟩]
def state10 : List Endpoint := [⟨246, true, (114357/1000000)⟩, ⟨279, true, (166009/1000000)⟩, ⟨127, true, (128959/500000)⟩, ⟨17, true, (35869/250000)⟩, ⟨579, true, (27793/250000)⟩, ⟨578, true, (66991/500000)⟩, ⟨457, true, (129401/1000000)⟩, ⟨45, true, (229491/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [76, 81, 70, 38, 13, 83, 24], ⟨126, true, (213139/1000000)⟩⟩, ⟨.polynomial 54, [45, 81, 14, 95, 4, 87, 37], ⟨128, true, (43863/250000)⟩⟩, ⟨.polynomial 55, [86, 79, 21, 89, 0, 81, 45], ⟨258, true, (33097/200000)⟩⟩, ⟨.polynomial 56, [10, 77, 26, 47, 94, 79, 46], ⟨56, true, (185889/1000000)⟩⟩, ⟨.polynomial 57, [0, 17, 45, 48, 94, 78, 57], ⟨67, true, (114033/1000000)⟩⟩, ⟨.polynomial 22, [89, 78, 75, 43, 19, 79, 39], ⟨356, true, (28013/125000)⟩⟩, ⟨.polynomial 58, [78, 19, 14, 77, 83, 76, 48], ⟨178, true, (154101/1000000)⟩⟩, ⟨.polynomial 59, [35, 3, 90], ⟨25, true, (396653/1000000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (396653/1000000)⟩, ⟨178, true, (154101/1000000)⟩, ⟨356, true, (28013/125000)⟩, ⟨67, true, (114033/1000000)⟩, ⟨56, true, (185889/1000000)⟩, ⟨258, true, (33097/200000)⟩, ⟨128, true, (43863/250000)⟩, ⟨126, true, (213139/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨25, true, (396653/1000000)⟩, ⟨178, true, (154101/1000000)⟩, ⟨356, true, (28013/125000)⟩, ⟨67, true, (114033/1000000)⟩, ⟨56, true, (185889/1000000)⟩, ⟨258, true, (33097/200000)⟩, ⟨126, true, (213139/1000000)⟩, ⟨246, true, (114357/1000000)⟩, ⟨279, true, (166009/1000000)⟩, ⟨127, true, (128959/500000)⟩, ⟨17, true, (35869/250000)⟩, ⟨579, true, (27793/250000)⟩, ⟨578, true, (66991/500000)⟩, ⟨457, true, (129401/1000000)⟩, ⟨358, true, (110559/1000000)⟩, ⟨123, true, (166079/1000000)⟩, ⟨137, true, (60697/200000)⟩, ⟨257, true, (306771/1000000)⟩, ⟨237, true, (1513/5000)⟩, ⟨48, true, (12969/40000)⟩, ⟨34, true, (357693/1000000)⟩, ⟨247, false, (69529/100000)⟩, ⟨257, false, (449361/1000000)⟩, ⟨36, true, (31609/250000)⟩, ⟨26, true, (29441/250000)⟩, ⟨78, false, (727417/1000000)⟩, ⟨346, true, (138257/1000000)⟩, ⟨567, true, (120771/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 22, 23, 25, 26, 30, 33, 35, 36, 43, 45, 49, 50, 55, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 104] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [23, 4, 2], ⟨35, true, (536429/1000000)⟩⟩, ⟨.polynomial 27, [67, 11, 49], ⟨15, true, (82369/250000)⟩⟩, ⟨.polynomial 61, [36, 19, 50], ⟨127, false, (43741/100000)⟩⟩, ⟨.polynomial 31, [35, 19, 51], ⟨357, false, (48001/100000)⟩⟩, ⟨.polynomial 33, [17, 53, 52], ⟨145, true, (315401/1000000)⟩⟩, ⟨.polynomial 62, [53, 17, 6], ⟨158, true, (381083/1000000)⟩⟩, ⟨.polynomial 63, [33, 17, 50], ⟨569, true, (324943/1000000)⟩⟩, ⟨.polynomial 35, [25, 29], ⟨235, true, (2121/12500)⟩⟩]
def state12 : List Endpoint := [⟨235, true, (2121/12500)⟩, ⟨569, true, (324943/1000000)⟩, ⟨158, true, (381083/1000000)⟩, ⟨145, true, (315401/1000000)⟩, ⟨357, false, (48001/100000)⟩, ⟨127, false, (43741/100000)⟩, ⟨15, true, (82369/250000)⟩, ⟨35, true, (536429/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [26, 29], ⟨234, true, (19387/200000)⟩⟩, ⟨.polynomial 37, [7], ⟨13, true, (82369/250000)⟩⟩, ⟨.polynomial 38, [5], ⟨134, false, (684599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [54, 18, 78, 35, 9, 72, 6], ⟨156, true, (184381/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [55, 19, 79, 36, 78, 29, 25], ⟨567, true, (5121/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [54, 39, 80, 36, 23, 29, 62], ⟨167, true, (62567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 16, 18, 37, 33, 68, 64], ⟨468, true, (3803/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [40, 60, 79, 18, 86, 33, 78], ⟨236, true, (119797/1000000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (119797/1000000)⟩, ⟨468, true, (3803/25000)⟩, ⟨167, true, (62567/500000)⟩, ⟨567, true, (5121/40000)⟩, ⟨156, true, (184381/500000)⟩, ⟨134, false, (684599/1000000)⟩, ⟨13, true, (82369/250000)⟩, ⟨234, true, (19387/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [50, 4, 22, 76, 50], ⟨126, false, (375419/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [51, 5, 23, 77, 8, 73, 72], ⟨346, true, (141359/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,3, true⟩, [52, 66, 27, 35, 89, 58, 57], ⟨37, false, (344731/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,8, true⟩, [53, 67, 28, 36, 88, 56, 55], ⟨78, false, (723539/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, false⟩, [54, 68, 29, 37, 12, 73], ⟨357, true, (136577/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [55, 69, 30, 38, 36, 53], ⟨137, false, (439501/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [56, 70, 31, 39, 84, 17], ⟨457, true, (6683/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [57, 71, 32, 40, 28, 17], ⟨578, true, (19753/125000)⟩⟩]
def state14 : List Endpoint := [⟨578, true, (19753/125000)⟩, ⟨457, true, (6683/50000)⟩, ⟨137, false, (439501/1000000)⟩, ⟨357, true, (136577/500000)⟩, ⟨78, false, (723539/1000000)⟩, ⟨37, false, (344731/500000)⟩, ⟨346, true, (141359/1000000)⟩, ⟨126, false, (375419/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [46, 11, 82, 84, 83, 32], ⟨269, true, (177987/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [47, 12, 83, 85, 22, 73], ⟨167, false, (23711/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [59, 19, 1, 86, 59], ⟨569, false, (241001/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [59, 15, 79, 29, 98, 27, 97], ⟨26, true, (62609/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [60, 16, 80, 30, 27, 18], ⟨36, true, (70579/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [61, 17, 81, 31, 19, 27], ⟨16, true, (173577/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [62, 18, 82, 32, 62], ⟨356, false, (414733/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [63, 19, 83, 33, 59, 62], ⟨456, false, (395637/1000000)⟩⟩]
def state15 : List Endpoint := [⟨456, false, (395637/1000000)⟩, ⟨356, false, (414733/1000000)⟩, ⟨16, true, (173577/1000000)⟩, ⟨36, true, (70579/500000)⟩, ⟨26, true, (62609/500000)⟩, ⟨569, false, (241001/500000)⟩, ⟨167, false, (23711/100000)⟩, ⟨269, true, (177987/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 80, 48, 11, 103, 32, 102], ⟨27, true, (198139/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [65, 81, 49, 12, 25, 67], ⟨257, false, (110119/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [12, 20, 85, 86, 90, 29, 11], ⟨456, true, (8313/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [13, 21, 86, 87, 49, 29, 11], ⟨568, true, (88923/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [67, 84, 85, 13, 56, 35, 26], ⟨37, true, (1473/4000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [10, 81, 48, 24, 35, 7, 102], ⟨17, true, (157211/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [11, 82, 49, 25, 97, 13], ⟨279, true, (43739/250000)⟩⟩, ⟨.polynomial 65, [11, 106, 46], ⟨24, true, (13303/40000)⟩⟩]
def state16 : List Endpoint := [⟨24, true, (13303/40000)⟩, ⟨279, true, (43739/250000)⟩, ⟨17, true, (157211/1000000)⟩, ⟨37, true, (1473/4000)⟩, ⟨568, true, (88923/500000)⟩, ⟨456, true, (8313/50000)⟩, ⟨257, false, (110119/250000)⟩, ⟨27, true, (198139/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨24, true, (13303/40000)⟩, ⟨279, true, (43739/250000)⟩, ⟨17, true, (157211/1000000)⟩, ⟨37, true, (1473/4000)⟩, ⟨568, true, (88923/500000)⟩, ⟨456, true, (8313/50000)⟩, ⟨257, false, (110119/250000)⟩, ⟨27, true, (198139/1000000)⟩, ⟨456, false, (395637/1000000)⟩, ⟨356, false, (414733/1000000)⟩, ⟨36, true, (70579/500000)⟩, ⟨569, false, (241001/500000)⟩, ⟨167, false, (23711/100000)⟩, ⟨578, true, (19753/125000)⟩, ⟨457, true, (6683/50000)⟩, ⟨137, false, (439501/1000000)⟩, ⟨78, false, (723539/1000000)⟩, ⟨37, false, (344731/500000)⟩, ⟨346, true, (141359/1000000)⟩, ⟨126, false, (375419/1000000)⟩, ⟨236, true, (119797/1000000)⟩, ⟨468, true, (3803/25000)⟩, ⟨167, true, (62567/500000)⟩, ⟨567, true, (5121/40000)⟩, ⟨156, true, (184381/500000)⟩, ⟨134, false, (684599/1000000)⟩, ⟨13, true, (82369/250000)⟩, ⟨234, true, (19387/200000)⟩, ⟨235, true, (2121/12500)⟩, ⟨357, false, (48001/100000)⟩, ⟨127, false, (43741/100000)⟩, ⟨178, true, (154101/1000000)⟩, ⟨356, true, (28013/125000)⟩, ⟨56, true, (185889/1000000)⟩, ⟨126, true, (213139/1000000)⟩, ⟨358, true, (110559/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 37, 41, 42, 44, 46, 54, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 66, [10, 33, 32], ⟨35, true, (551151/1000000)⟩⟩, ⟨.polynomial 42, [73, 70, 22], ⟨48, true, (8453/25000)⟩⟩, ⟨.polynomial 43, [73, 4, 55], ⟨15, true, (343211/1000000)⟩⟩, ⟨.polynomial 44, [23, 66, 59], ⟨237, true, (305797/1000000)⟩⟩, ⟨.polynomial 45, [69, 67, 27], ⟨257, true, (12561/40000)⟩⟩, ⟨.polynomial 45, [11, 70, 68], ⟨567, false, (63619/250000)⟩⟩, ⟨.polynomial 46, [63, 62, 28], ⟨137, true, (155567/500000)⟩⟩, ⟨.polynomial 47, [21, 61, 60], ⟨145, true, (15983/50000)⟩⟩]
def state17 : List Endpoint := [⟨145, true, (15983/50000)⟩, ⟨137, true, (155567/500000)⟩, ⟨567, false, (63619/250000)⟩, ⟨257, true, (12561/40000)⟩, ⟨237, true, (305797/1000000)⟩, ⟨15, true, (343211/1000000)⟩, ⟨48, true, (8453/25000)⟩, ⟨35, true, (551151/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 67, [61, 21, 39], ⟨158, true, (3241/8000)⟩⟩, ⟨.polynomial 7, [74, 10, 73, 72, 15], ⟨269, true, (183467/1000000)⟩⟩, ⟨.polynomial 48, [86, 3, 36, 6, 27], ⟨123, true, (1881/10000)⟩⟩, ⟨.polynomial 68, [57, 36, 37, 72, 69], ⟨34, false, (805987/1000000)⟩⟩, ⟨.polynomial 69, [38, 47, 85, 70, 58], ⟨138, true, (23039/200000)⟩⟩, ⟨.polynomial 70, [39, 69, 16, 70, 28], ⟨36, true, (147641/1000000)⟩⟩, ⟨.polynomial 49, [75, 1, 73, 72, 39], ⟨358, true, (57529/500000)⟩⟩, ⟨.polynomial 50, [14, 7, 12, 76, 55], ⟨45, true, (249367/1000000)⟩⟩]
def state18 : List Endpoint := [⟨45, true, (249367/1000000)⟩, ⟨358, true, (57529/500000)⟩, ⟨36, true, (147641/1000000)⟩, ⟨138, true, (23039/200000)⟩, ⟨34, false, (805987/1000000)⟩, ⟨123, true, (1881/10000)⟩, ⟨269, true, (183467/1000000)⟩, ⟨158, true, (3241/8000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [44, 7, 82, 1, 56], ⟨258, true, (169529/1000000)⟩⟩, ⟨.polynomial 51, [84, 70, 12, 9, 59], ⟨457, true, (137991/1000000)⟩⟩, ⟨.polynomial 52, [13, 9, 1, 71, 60], ⟨578, true, (85397/500000)⟩⟩, ⟨.polynomial 10, [14, 71, 83, 72, 61], ⟨579, true, (55989/500000)⟩⟩, ⟨.polynomial 11, [9, 73, 86, 13, 60], ⟨127, true, (266311/1000000)⟩⟩, ⟨.polynomial 72, [40, 30, 86, 78, 45], ⟨236, false, (199383/500000)⟩⟩, ⟨.polynomial 73, [56, 78, 85, 79, 34], ⟨236, true, (60037/500000)⟩⟩, ⟨.polynomial 74, [88, 73, 86, 27, 17], ⟨268, true, (49491/500000)⟩⟩]
def state19 : List Endpoint := [⟨268, true, (49491/500000)⟩, ⟨236, true, (60037/500000)⟩, ⟨236, false, (199383/500000)⟩, ⟨127, true, (266311/1000000)⟩, ⟨579, true, (55989/500000)⟩, ⟨578, true, (85397/500000)⟩, ⟨457, true, (137991/1000000)⟩, ⟨258, true, (169529/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 75, [20, 77, 19, 17, 54], ⟨357, true, (144193/500000)⟩⟩, ⟨.polynomial 16, [89, 74, 15, 5, 36], ⟨279, true, (88263/500000)⟩⟩, ⟨.polynomial 19, [87, 60, 18, 3, 86, 91, 66], ⟨246, true, (1501/12500)⟩⟩, ⟨.polynomial 20, [85, 90, 80, 4, 20, 92, 56], ⟨126, true, (54501/250000)⟩⟩, ⟨.polynomial 54, [54, 90, 21, 102, 30, 96, 45], ⟨128, true, (393/2000)⟩⟩, ⟨.polynomial 55, [95, 88, 20, 56, 0, 90, 54], ⟨258, true, (18709/100000)⟩⟩, ⟨.polynomial 76, [30, 87, 3, 56, 102, 19, 55], ⟨26, true, (64261/500000)⟩⟩, ⟨.polynomial 56, [15, 88, 36, 57, 103, 89, 56], ⟨56, true, (26021/125000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (26021/125000)⟩, ⟨26, true, (64261/500000)⟩, ⟨258, true, (18709/100000)⟩, ⟨128, true, (393/2000)⟩, ⟨126, true, (54501/250000)⟩, ⟨246, true, (1501/12500)⟩, ⟨279, true, (88263/500000)⟩, ⟨357, true, (144193/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨56, true, (26021/125000)⟩, ⟨26, true, (64261/500000)⟩, ⟨258, true, (18709/100000)⟩, ⟨126, true, (54501/250000)⟩, ⟨246, true, (1501/12500)⟩, ⟨279, true, (88263/500000)⟩, ⟨357, true, (144193/500000)⟩, ⟨268, true, (49491/500000)⟩, ⟨236, true, (60037/500000)⟩, ⟨236, false, (199383/500000)⟩, ⟨127, true, (266311/1000000)⟩, ⟨579, true, (55989/500000)⟩, ⟨578, true, (85397/500000)⟩, ⟨457, true, (137991/1000000)⟩, ⟨358, true, (57529/500000)⟩, ⟨36, true, (147641/1000000)⟩, ⟨34, false, (805987/1000000)⟩, ⟨123, true, (1881/10000)⟩, ⟨137, true, (155567/500000)⟩, ⟨257, true, (12561/40000)⟩, ⟨15, true, (343211/1000000)⟩, ⟨48, true, (8453/25000)⟩, ⟨17, true, (157211/1000000)⟩, ⟨568, true, (88923/500000)⟩, ⟨456, true, (8313/50000)⟩, ⟨257, false, (110119/250000)⟩, ⟨27, true, (198139/1000000)⟩, ⟨456, false, (395637/1000000)⟩, ⟨356, false, (414733/1000000)⟩, ⟨78, false, (723539/1000000)⟩, ⟨346, true, (141359/1000000)⟩, ⟨567, true, (5121/40000)⟩, ⟨156, true, (184381/500000)⟩, ⟨13, true, (82369/250000)⟩, ⟨127, false, (43741/100000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 25, 27, 29, 30, 34, 36, 37, 38, 39, 40, 41, 48, 50, 55, 56, 58, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [0, 18, 31, 33, 69, 56, 39], ⟨67, true, (131887/1000000)⟩⟩, ⟨.polynomial 22, [65, 56, 53, 9, 20, 57, 35], ⟨356, true, (4797/20000)⟩⟩, ⟨.polynomial 77, [59, 72, 22, 32, 35, 26, 47], ⟨146, true, (95743/500000)⟩⟩, ⟨.polynomial 78, [76, 26, 69, 3, 74, 66, 31], ⟨28, true, (53707/500000)⟩⟩, ⟨.polynomial 58, [58, 22, 18, 57, 62, 56, 39], ⟨178, true, (157793/1000000)⟩⟩, ⟨.polynomial 59, [6, 5, 68], ⟨25, true, (42969/100000)⟩⟩, ⟨.polynomial 26, [21, 76, 36], ⟨34, true, (191/500)⟩⟩, ⟨.polynomial 60, [22, 7, 5], ⟨35, true, (595659/1000000)⟩⟩]
def state21 : List Endpoint := [⟨35, true, (595659/1000000)⟩, ⟨34, true, (191/500)⟩, ⟨25, true, (42969/100000)⟩, ⟨178, true, (157793/1000000)⟩, ⟨28, true, (53707/500000)⟩, ⟨146, true, (95743/500000)⟩, ⟨356, true, (4797/20000)⟩, ⟨67, true, (131887/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 79, [17, 71, 36], ⟨235, false, (720499/1000000)⟩⟩, ⟨.polynomial 80, [17, 70, 64], ⟨237, true, (153037/500000)⟩⟩, ⟨.polynomial 61, [51, 29, 62], ⟨127, false, (107539/250000)⟩⟩, ⟨.polynomial 81, [72, 18, 60], ⟨278, true, (142491/500000)⟩⟩, ⟨.polynomial 82, [10, 68, 44], ⟨135, true, (175403/250000)⟩⟩, ⟨.polynomial 31, [52, 31, 65], ⟨357, false, (472361/1000000)⟩⟩, ⟨.polynomial 33, [27, 67, 66], ⟨145, true, (323991/1000000)⟩⟩, ⟨.polynomial 62, [67, 27, 10], ⟨158, true, (421587/1000000)⟩⟩]
def state22 : List Endpoint := [⟨158, true, (421587/1000000)⟩, ⟨145, true, (323991/1000000)⟩, ⟨357, false, (472361/1000000)⟩, ⟨135, true, (175403/250000)⟩, ⟨278, true, (142491/500000)⟩, ⟨127, false, (107539/250000)⟩, ⟨237, true, (153037/500000)⟩, ⟨235, false, (720499/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 63, [47, 27, 64], ⟨569, true, (333003/1000000)⟩⟩, ⟨.polynomial 83, [38, 64], ⟨248, true, (55031/500000)⟩⟩, ⟨.polynomial 35, [8, 43], ⟨235, true, (87143/500000)⟩⟩, ⟨.polynomial 84, [17, 46], ⟨346, true, (147089/1000000)⟩⟩, ⟨.polynomial 37, [40], ⟨13, true, (343211/1000000)⟩⟩, ⟨.polynomial 38, [6], ⟨134, false, (676009/1000000)⟩⟩, ⟨.polynomial 39, [9], ⟨345, false, (74597/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [70, 27, 93, 24, 43, 87, 8], ⟨156, true, (188603/500000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (188603/500000)⟩, ⟨345, false, (74597/250000)⟩, ⟨134, false, (676009/1000000)⟩, ⟨13, true, (343211/1000000)⟩, ⟨346, true, (147089/1000000)⟩, ⟨235, true, (87143/500000)⟩, ⟨248, true, (55031/500000)⟩, ⟨569, true, (333003/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [71, 28, 94, 25, 93, 43, 37], ⟨567, true, (13117/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 5, 95, 40, 47, 43, 78], ⟨167, true, (129887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 24, 26, 41, 47, 84, 80], ⟨468, true, (40019/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [70, 79, 49, 96, 97, 51, 24], ⟨467, true, (15541/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [57, 77, 95, 27, 101, 18, 94], ⟨236, true, (120387/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [70, 5, 32, 92, 70], ⟨126, false, (14679/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,3, true⟩, [71, 82, 40, 49, 103, 75, 74], ⟨37, false, (343793/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [72, 83, 41, 50, 48, 70], ⟨137, false, (21473/50000)⟩⟩]
def state24 : List Endpoint := [⟨137, false, (21473/50000)⟩, ⟨37, false, (343793/500000)⟩, ⟨126, false, (14679/40000)⟩, ⟨236, true, (120387/1000000)⟩, ⟨467, true, (15541/125000)⟩, ⟨468, true, (40019/250000)⟩, ⟨167, true, (129887/1000000)⟩, ⟨567, true, (13117/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [73, 84, 42, 51, 97, 17], ⟨457, true, (27923/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [74, 85, 43, 52, 35, 17], ⟨578, true, (178919/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [59, 9, 95, 97, 28, 60], ⟨26, true, (33139/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,8, false⟩, [60, 10, 96, 98, 37, 23], ⟨268, true, (99671/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [61, 11, 97, 99, 98, 41], ⟨269, true, (91899/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [62, 12, 98, 100, 26, 89], ⟨167, false, (228879/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [78, 21, 1, 101, 78], ⟨569, false, (476191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [78, 15, 95, 37, 31, 18], ⟨36, true, (491/3125)⟩⟩]
def state25 : List Endpoint := [⟨36, true, (491/3125)⟩, ⟨569, false, (476191/1000000)⟩, ⟨167, false, (228879/1000000)⟩, ⟨269, true, (91899/500000)⟩, ⟨268, true, (99671/1000000)⟩, ⟨26, true, (33139/250000)⟩, ⟨578, true, (178919/1000000)⟩, ⟨457, true, (27923/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨36, true, (491/3125)⟩, ⟨569, false, (476191/1000000)⟩, ⟨167, false, (228879/1000000)⟩, ⟨269, true, (91899/500000)⟩, ⟨268, true, (99671/1000000)⟩, ⟨26, true, (33139/250000)⟩, ⟨578, true, (178919/1000000)⟩, ⟨457, true, (27923/200000)⟩, ⟨137, false, (21473/50000)⟩, ⟨37, false, (343793/500000)⟩, ⟨126, false, (14679/40000)⟩, ⟨236, true, (120387/1000000)⟩, ⟨467, true, (15541/125000)⟩, ⟨468, true, (40019/250000)⟩, ⟨167, true, (129887/1000000)⟩, ⟨567, true, (13117/100000)⟩, ⟨156, true, (188603/500000)⟩, ⟨345, false, (74597/250000)⟩, ⟨134, false, (676009/1000000)⟩, ⟨13, true, (343211/1000000)⟩, ⟨346, true, (147089/1000000)⟩, ⟨235, true, (87143/500000)⟩, ⟨248, true, (55031/500000)⟩, ⟨145, true, (323991/1000000)⟩, ⟨357, false, (472361/1000000)⟩, ⟨127, false, (107539/250000)⟩, ⟨235, false, (720499/1000000)⟩, ⟨35, true, (595659/1000000)⟩, ⟨34, true, (191/500)⟩, ⟨25, true, (42969/100000)⟩, ⟨178, true, (157793/1000000)⟩, ⟨28, true, (53707/500000)⟩, ⟨356, true, (4797/20000)⟩, ⟨56, true, (26021/125000)⟩, ⟨258, true, (18709/100000)⟩, ⟨126, true, (54501/250000)⟩, ⟨246, true, (1501/12500)⟩, ⟨357, true, (144193/500000)⟩, ⟨579, true, (55989/500000)⟩, ⟨358, true, (57529/500000)⟩, ⟨137, true, (155567/500000)⟩, ⟨15, true, (343211/1000000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 29, 31, 32, 33, 34, 35, 36, 38, 40, 42, 43, 44, 46, 51, 54, 58, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [45, 16, 62, 32, 19, 41], ⟨16, true, (184119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [46, 17, 63, 33, 46], ⟨356, false, (406289/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [47, 18, 64, 34, 19, 46], ⟨456, false, (3119/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 61, 43, 40, 80, 32, 79], ⟨27, true, (53129/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [49, 62, 44, 41, 25, 51], ⟨257, false, (432681/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [13, 19, 66, 67, 70, 28, 12], ⟨456, true, (170409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 64, 65, 13, 34, 33, 25], ⟨37, true, (391229/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [8, 61, 45, 22, 48, 6, 80], ⟨17, true, (163293/1000000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (163293/1000000)⟩, ⟨37, true, (391229/1000000)⟩, ⟨456, true, (170409/1000000)⟩, ⟨257, false, (432681/1000000)⟩, ⟨27, true, (53129/250000)⟩, ⟨456, false, (3119/8000)⟩, ⟨356, false, (406289/1000000)⟩, ⟨16, true, (184119/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [9, 62, 46, 23, 75, 11], ⟨279, true, (89379/500000)⟩⟩, ⟨.polynomial 85, [14, 42, 77], ⟨25, true, (108431/250000)⟩⟩, ⟨.polynomial 66, [10, 43, 42], ⟨35, true, (302569/500000)⟩⟩, ⟨.polynomial 42, [86, 83, 24], ⟨48, true, (86519/250000)⟩⟩, ⟨.polynomial 43, [86, 4, 70], ⟨15, true, (349293/1000000)⟩⟩, ⟨.polynomial 44, [24, 79, 74], ⟨237, true, (306387/1000000)⟩⟩, ⟨.polynomial 86, [50, 80, 26], ⟨247, true, (5272/15625)⟩⟩, ⟨.polynomial 45, [83, 81, 30], ⟨257, true, (31717/100000)⟩⟩]
def state27 : List Endpoint := [⟨257, true, (31717/100000)⟩, ⟨247, true, (5272/15625)⟩, ⟨237, true, (306387/1000000)⟩, ⟨15, true, (349293/1000000)⟩, ⟨48, true, (86519/250000)⟩, ⟨35, true, (302569/500000)⟩, ⟨25, true, (108431/250000)⟩, ⟨279, true, (89379/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 87, [82, 20, 71], ⟨278, true, (285671/1000000)⟩⟩, ⟨.polynomial 88, [49, 79, 33], ⟨135, true, (88757/125000)⟩⟩, ⟨.polynomial 46, [80, 79, 32], ⟨137, true, (315887/1000000)⟩⟩, ⟨.polynomial 47, [26, 78, 77], ⟨145, true, (65123/200000)⟩⟩, ⟨.polynomial 67, [78, 26, 50], ⟨158, true, (26857/62500)⟩⟩, ⟨.polynomial 89, [11, 87, 17, 89, 16], ⟨26, true, (69451/500000)⟩⟩, ⟨.polynomial 7, [90, 13, 89, 88, 17], ⟨269, true, (187589/1000000)⟩⟩, ⟨.polynomial 48, [100, 4, 42, 9, 32], ⟨123, true, (195659/1000000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (195659/1000000)⟩, ⟨269, true, (187589/1000000)⟩, ⟨26, true, (69451/500000)⟩, ⟨158, true, (26857/62500)⟩, ⟨145, true, (65123/200000)⟩, ⟨137, true, (315887/1000000)⟩, ⟨135, true, (88757/125000)⟩, ⟨278, true, (285671/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 68, [75, 42, 43, 89, 6], ⟨34, false, (774769/1000000)⟩⟩, ⟨.polynomial 70, [44, 86, 18, 87, 33], ⟨36, true, (159043/1000000)⟩⟩, ⟨.polynomial 8, [2, 65, 97, 8, 52], ⟨138, true, (122897/1000000)⟩⟩, ⟨.polynomial 49, [92, 0, 90, 9, 45], ⟨358, true, (120137/1000000)⟩⟩, ⟨.polynomial 50, [17, 8, 15, 93, 73], ⟨45, true, (10961/40000)⟩⟩, ⟨.polynomial 52, [13, 8, 63, 87, 76], ⟨578, true, (183581/1000000)⟩⟩, ⟨.polynomial 10, [14, 87, 97, 88, 77], ⟨579, true, (14041/125000)⟩⟩, ⟨.polynomial 90, [13, 91, 3, 11, 74], ⟨345, true, (127027/1000000)⟩⟩]
def state29 : List Endpoint := [⟨345, true, (127027/1000000)⟩, ⟨579, true, (14041/125000)⟩, ⟨578, true, (183581/1000000)⟩, ⟨45, true, (10961/40000)⟩, ⟨358, true, (120137/1000000)⟩, ⟨138, true, (122897/1000000)⟩, ⟨36, true, (159043/1000000)⟩, ⟨34, false, (774769/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨345, true, (127027/1000000)⟩, ⟨579, true, (14041/125000)⟩, ⟨578, true, (183581/1000000)⟩, ⟨45, true, (10961/40000)⟩, ⟨358, true, (120137/1000000)⟩, ⟨36, true, (159043/1000000)⟩, ⟨34, false, (774769/1000000)⟩, ⟨123, true, (195659/1000000)⟩, ⟨269, true, (187589/1000000)⟩, ⟨26, true, (69451/500000)⟩, ⟨145, true, (65123/200000)⟩, ⟨137, true, (315887/1000000)⟩, ⟨135, true, (88757/125000)⟩, ⟨278, true, (285671/1000000)⟩, ⟨257, true, (31717/100000)⟩, ⟨247, true, (5272/15625)⟩, ⟨237, true, (306387/1000000)⟩, ⟨15, true, (349293/1000000)⟩, ⟨48, true, (86519/250000)⟩, ⟨17, true, (163293/1000000)⟩, ⟨456, true, (170409/1000000)⟩, ⟨257, false, (432681/1000000)⟩, ⟨27, true, (53129/250000)⟩, ⟨456, false, (3119/8000)⟩, ⟨356, false, (406289/1000000)⟩, ⟨569, false, (476191/1000000)⟩, ⟨167, false, (228879/1000000)⟩, ⟨37, false, (343793/500000)⟩, ⟨126, false, (14679/40000)⟩, ⟨567, true, (13117/100000)⟩, ⟨156, true, (188603/500000)⟩, ⟨345, false, (74597/250000)⟩, ⟨134, false, (676009/1000000)⟩, ⟨13, true, (343211/1000000)⟩, ⟨346, true, (147089/1000000)⟩, ⟨248, true, (55031/500000)⟩, ⟨357, false, (472361/1000000)⟩, ⟨127, false, (107539/250000)⟩, ⟨28, true, (53707/500000)⟩, ⟨126, true, (54501/250000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27, 28, 29, 30, 33, 34, 41, 42, 47, 48, 49, 50, 51, 52, 54, 56, 57, 63, 67, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 72, [28, 24, 63, 58, 30], ⟨236, false, (372341/1000000)⟩⟩, ⟨.polynomial 73, [40, 58, 62, 59, 27], ⟨236, true, (126369/1000000)⟩⟩, ⟨.polynomial 75, [18, 56, 16, 13, 38], ⟨127, true, (136213/500000)⟩⟩, ⟨.polynomial 75, [19, 57, 17, 14, 40], ⟨357, true, (74789/250000)⟩⟩, ⟨.polynomial 13, [19, 58, 18, 59, 41], ⟨457, true, (1769/12500)⟩⟩, ⟨.polynomial 16, [67, 56, 13, 6, 30], ⟨279, true, (44947/250000)⟩⟩, ⟨.polynomial 19, [6, 45, 16, 4, 66, 69, 48], ⟨246, true, (31199/250000)⟩⟩, ⟨.polynomial 20, [19, 68, 61, 5, 18, 70, 43], ⟨126, true, (226871/1000000)⟩⟩]
def state30 : List Endpoint := [⟨126, true, (226871/1000000)⟩, ⟨246, true, (31199/250000)⟩, ⟨279, true, (44947/250000)⟩, ⟨457, true, (1769/12500)⟩, ⟨357, true, (74789/250000)⟩, ⟨127, true, (136213/500000)⟩, ⟨236, true, (126369/1000000)⟩, ⟨236, false, (372341/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 54, [41, 21, 19, 46, 27, 74, 35], ⟨128, true, (214027/1000000)⟩⟩, ⟨.polynomial 91, [9, 0, 19, 75, 21, 44, 41], ⟨258, true, (100309/500000)⟩⟩, ⟨.polynomial 56, [13, 68, 30, 43, 80, 22, 42], ⟨56, true, (221899/1000000)⟩⟩, ⟨.polynomial 22, [75, 68, 65, 9, 25, 69, 48], ⟨356, true, (15371/62500)⟩⟩, ⟨.polynomial 77, [24, 82, 29, 46, 45, 32, 60], ⟨146, true, (50171/250000)⟩⟩, ⟨.polynomial 58, [69, 24, 17, 68, 72, 67, 44], ⟨178, true, (164883/1000000)⟩⟩, ⟨.polynomial 59, [23, 3, 77], ⟨25, true, (453801/1000000)⟩⟩, ⟨.polynomial 60, [20, 4, 3], ⟨35, true, (313439/500000)⟩⟩]
def state31 : List Endpoint := [⟨35, true, (313439/500000)⟩, ⟨25, true, (453801/1000000)⟩, ⟨178, true, (164883/1000000)⟩, ⟨146, true, (50171/250000)⟩, ⟨356, true, (15371/62500)⟩, ⟨56, true, (221899/1000000)⟩, ⟨258, true, (100309/500000)⟩, ⟨128, true, (214027/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 79, [15, 79, 40], ⟨235, false, (68563/100000)⟩⟩, ⟨.polynomial 80, [15, 78, 74], ⟨237, true, (312369/1000000)⟩⟩, ⟨.polynomial 92, [11, 10, 5], ⟨124, true, (552351/1000000)⟩⟩, ⟨.polynomial 93, [82, 11, 49], ⟨125, true, (697077/1000000)⟩⟩, ⟨.polynomial 61, [64, 34, 74], ⟨127, false, (427011/1000000)⟩⟩, ⟨.polynomial 94, [55, 79, 8], ⟨134, true, (440773/1000000)⟩⟩, ⟨.polynomial 82, [10, 80, 52], ⟨135, true, (358071/500000)⟩⟩, ⟨.polynomial 33, [18, 78, 77], ⟨145, true, (2047/6250)⟩⟩]
def state32 : List Endpoint := [⟨145, true, (2047/6250)⟩, ⟨135, true, (358071/500000)⟩, ⟨134, true, (440773/1000000)⟩, ⟨127, false, (427011/1000000)⟩, ⟨125, true, (697077/1000000)⟩, ⟨124, true, (552351/1000000)⟩, ⟨237, true, (312369/1000000)⟩, ⟨235, false, (68563/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 62, [78, 26, 10], ⟨158, true, (55183/125000)⟩⟩, ⟨.polynomial 63, [54, 26, 76], ⟨569, true, (168249/500000)⟩⟩, ⟨.polynomial 35, [8, 47], ⟨235, true, (180251/1000000)⟩⟩, ⟨.polynomial 84, [15, 50], ⟨346, true, (152207/1000000)⟩⟩, ⟨.polynomial 37, [45], ⟨13, true, (349293/1000000)⟩⟩, ⟨.polynomial 38, [5], ⟨134, false, (4203/6250)⟩⟩, ⟨.polynomial 38, [8], ⟨145, false, (559227/1000000)⟩⟩, ⟨.polynomial 39, [31], ⟨135, false, (872973/1000000)⟩⟩]
def state33 : List Endpoint := [⟨135, false, (872973/1000000)⟩, ⟨145, false, (559227/1000000)⟩, ⟨134, false, (4203/6250)⟩, ⟨13, true, (349293/1000000)⟩, ⟨346, true, (152207/1000000)⟩, ⟨235, true, (180251/1000000)⟩, ⟨569, true, (168249/500000)⟩, ⟨158, true, (55183/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨135, false, (872973/1000000)⟩, ⟨145, false, (559227/1000000)⟩, ⟨134, false, (4203/6250)⟩, ⟨13, true, (349293/1000000)⟩, ⟨346, true, (152207/1000000)⟩, ⟨235, true, (180251/1000000)⟩, ⟨569, true, (168249/500000)⟩, ⟨158, true, (55183/125000)⟩, ⟨145, true, (2047/6250)⟩, ⟨135, true, (358071/500000)⟩, ⟨127, false, (427011/1000000)⟩, ⟨125, true, (697077/1000000)⟩, ⟨124, true, (552351/1000000)⟩, ⟨237, true, (312369/1000000)⟩, ⟨235, false, (68563/100000)⟩, ⟨35, true, (313439/500000)⟩, ⟨25, true, (453801/1000000)⟩, ⟨178, true, (164883/1000000)⟩, ⟨146, true, (50171/250000)⟩, ⟨356, true, (15371/62500)⟩, ⟨56, true, (221899/1000000)⟩, ⟨258, true, (100309/500000)⟩, ⟨126, true, (226871/1000000)⟩, ⟨246, true, (31199/250000)⟩, ⟨279, true, (44947/250000)⟩, ⟨457, true, (1769/12500)⟩, ⟨357, true, (74789/250000)⟩, ⟨127, true, (136213/500000)⟩, ⟨345, true, (127027/1000000)⟩, ⟨579, true, (14041/125000)⟩, ⟨358, true, (120137/1000000)⟩, ⟨36, true, (159043/1000000)⟩, ⟨34, false, (774769/1000000)⟩, ⟨123, true, (195659/1000000)⟩, ⟨26, true, (69451/500000)⟩, ⟨137, true, (315887/1000000)⟩, ⟨257, true, (31717/100000)⟩, ⟨15, true, (349293/1000000)⟩, ⟨48, true, (86519/250000)⟩, ⟨17, true, (163293/1000000)⟩, ⟨456, true, (170409/1000000)⟩, ⟨257, false, (432681/1000000)⟩, ⟨27, true, (53129/250000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (10257793639/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 36, 37, 38, 39, 41, 43, 46, 49, 50, 51, 52, 53, 54, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [9], ⟨345, false, (141929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [53, 24, 71, 35, 38, 12, 9], ⟨156, true, (381267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [54, 25, 72, 36, 71, 38, 27], ⟨567, true, (132981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [35, 7, 73, 34, 42, 38, 60], ⟨167, true, (133563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 23, 24, 35, 42, 65, 62], ⟨468, true, (16401/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 61, 44, 74, 75, 45, 23], ⟨467, true, (63663/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [52, 4, 28, 70, 52], ⟨126, false, (181457/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,3, true⟩, [53, 63, 34, 43, 79, 57, 56], ⟨37, false, (171693/250000)⟩⟩]
def state34 : List Endpoint := [⟨37, false, (171693/250000)⟩, ⟨126, false, (181457/500000)⟩, ⟨467, true, (63663/500000)⟩, ⟨468, true, (16401/100000)⟩, ⟨167, true, (133563/1000000)⟩, ⟨567, true, (132981/1000000)⟩, ⟨156, true, (381267/1000000)⟩, ⟨345, false, (141929/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [54, 64, 35, 44, 41, 8], ⟨137, false, (105883/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [55, 65, 36, 45, 74, 17], ⟨457, true, (142169/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [56, 66, 37, 46, 31, 17], ⟨578, true, (5923/31250)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [52, 8, 73, 75, 27, 53], ⟨26, true, (143217/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [53, 9, 74, 76, 75, 36], ⟨269, true, (187811/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [54, 10, 75, 77, 23, 69], ⟨167, false, (11173/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [59, 20, 1, 78, 59], ⟨569, false, (236089/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 13, 75, 34, 30, 18], ⟨36, true, (82593/500000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (82593/500000)⟩, ⟨569, false, (236089/500000)⟩, ⟨167, false, (11173/50000)⟩, ⟨269, true, (187811/1000000)⟩, ⟨26, true, (143217/1000000)⟩, ⟨578, true, (5923/31250)⟩, ⟨457, true, (142169/1000000)⟩, ⟨137, false, (105883/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [16, 14, 76, 35, 19, 53], ⟨16, true, (189763/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [17, 15, 77, 36, 17], ⟨356, false, (199353/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 16, 78, 37, 17, 19], ⟨456, false, (75877/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 75, 54, 45, 91, 35, 90], ⟨27, true, (55889/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [20, 76, 55, 46, 25, 66], ⟨257, false, (6654/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [21, 77, 56, 47, 21], ⟨357, false, (232043/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [13, 18, 81, 82, 50, 30, 12], ⟨456, true, (21797/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [8, 76, 52, 20, 60, 6, 91], ⟨17, true, (83249/500000)⟩⟩]
def state36 : List Endpoint := [⟨17, true, (83249/500000)⟩, ⟨456, true, (21797/125000)⟩, ⟨357, false, (232043/500000)⟩, ⟨257, false, (6654/15625)⟩, ⟨27, true, (55889/250000)⟩, ⟨456, false, (75877/200000)⟩, ⟨356, false, (199353/500000)⟩, ⟨16, true, (189763/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [9, 77, 53, 21, 87, 11], ⟨279, true, (22671/125000)⟩⟩, ⟨.polynomial 85, [13, 45, 89], ⟨25, true, (114529/250000)⟩⟩, ⟨.polynomial 66, [10, 46, 45], ⟨35, true, (633021/1000000)⟩⟩, ⟨.polynomial 42, [97, 94, 22], ⟨48, true, (35001/100000)⟩⟩, ⟨.polynomial 43, [97, 4, 84], ⟨15, true, (176249/500000)⟩⟩, ⟨.polynomial 86, [52, 91, 23], ⟨247, true, (172561/500000)⟩⟩, ⟨.polynomial 95, [94, 52, 28], ⟨125, true, (350569/500000)⟩⟩, ⟨.polynomial 45, [95, 93, 28], ⟨257, true, (318981/1000000)⟩⟩]
def state37 : List Endpoint := [⟨257, true, (318981/1000000)⟩, ⟨125, true, (350569/500000)⟩, ⟨247, true, (172561/500000)⟩, ⟨15, true, (176249/500000)⟩, ⟨48, true, (35001/100000)⟩, ⟨35, true, (633021/1000000)⟩, ⟨25, true, (114529/250000)⟩, ⟨279, true, (22671/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨257, true, (318981/1000000)⟩, ⟨125, true, (350569/500000)⟩, ⟨247, true, (172561/500000)⟩, ⟨15, true, (176249/500000)⟩, ⟨48, true, (35001/100000)⟩, ⟨35, true, (633021/1000000)⟩, ⟨25, true, (114529/250000)⟩, ⟨279, true, (22671/125000)⟩, ⟨17, true, (83249/500000)⟩, ⟨456, true, (21797/125000)⟩, ⟨357, false, (232043/500000)⟩, ⟨257, false, (6654/15625)⟩, ⟨27, true, (55889/250000)⟩, ⟨456, false, (75877/200000)⟩, ⟨356, false, (199353/500000)⟩, ⟨569, false, (236089/500000)⟩, ⟨167, false, (11173/50000)⟩, ⟨578, true, (5923/31250)⟩, ⟨457, true, (142169/1000000)⟩, ⟨37, false, (171693/250000)⟩, ⟨126, false, (181457/500000)⟩, ⟨167, true, (133563/1000000)⟩, ⟨567, true, (132981/1000000)⟩, ⟨156, true, (381267/1000000)⟩, ⟨345, false, (141929/500000)⟩, ⟨135, false, (872973/1000000)⟩, ⟨134, false, (4203/6250)⟩, ⟨13, true, (349293/1000000)⟩, ⟨346, true, (152207/1000000)⟩, ⟨235, true, (180251/1000000)⟩, ⟨127, false, (427011/1000000)⟩, ⟨124, true, (552351/1000000)⟩, ⟨237, true, (312369/1000000)⟩, ⟨235, false, (68563/100000)⟩, ⟨178, true, (164883/1000000)⟩, ⟨146, true, (50171/250000)⟩, ⟨356, true, (15371/62500)⟩, ⟨258, true, (100309/500000)⟩, ⟨126, true, (226871/1000000)⟩, ⟨345, true, (127027/1000000)⟩, ⟨358, true, (120137/1000000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 22, 24, 25, 28, 29, 30, 31, 32, 34, 35, 36, 37, 42, 44, 45, 46, 49, 50, 51, 53, 54, 60, 62, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 96, [28, 58, 35], ⟨134, true, (445891/1000000)⟩⟩, ⟨.polynomial 88, [37, 59, 24], ⟨135, true, (720203/1000000)⟩⟩, ⟨.polynomial 46, [60, 59, 23], ⟨137, true, (319563/1000000)⟩⟩, ⟨.polynomial 47, [21, 58, 57], ⟨145, true, (328169/1000000)⟩⟩, ⟨.polynomial 67, [58, 21, 38], ⟨158, true, (447419/1000000)⟩⟩, ⟨.polynomial 89, [11, 65, 17, 67, 16], ⟨26, true, (74433/500000)⟩⟩, ⟨.polynomial 7, [68, 13, 67, 66, 17], ⟨269, true, (95583/500000)⟩⟩, ⟨.polynomial 48, [76, 4, 34, 39, 26], ⟨123, true, (40429/200000)⟩⟩]
def state38 : List Endpoint := [⟨123, true, (40429/200000)⟩, ⟨269, true, (95583/500000)⟩, ⟨26, true, (74433/500000)⟩, ⟨158, true, (447419/1000000)⟩, ⟨145, true, (328169/1000000)⟩, ⟨137, true, (319563/1000000)⟩, ⟨135, true, (720203/1000000)⟩, ⟨134, true, (445891/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 68, [56, 34, 35, 47, 6], ⟨34, false, (94601/125000)⟩⟩, ⟨.polynomial 97, [14, 67, 36, 45, 34], ⟨36, true, (2073/12500)⟩⟩, ⟨.polynomial 8, [2, 50, 73, 8, 43], ⟨138, true, (133109/1000000)⟩⟩, ⟨.polynomial 49, [50, 0, 70, 9, 37], ⟨358, true, (124743/1000000)⟩⟩, ⟨.polynomial 98, [11, 68, 71, 8, 36], ⟨148, true, (63401/250000)⟩⟩, ⟨.polynomial 50, [18, 9, 16, 52, 38], ⟨45, true, (144629/500000)⟩⟩, ⟨.polynomial 99, [43, 10, 15, 53, 39], ⟨245, true, (169783/1000000)⟩⟩, ⟨.polynomial 52, [15, 10, 52, 69, 59], ⟨578, true, (4819/25000)⟩⟩]
def state39 : List Endpoint := [⟨578, true, (4819/25000)⟩, ⟨245, true, (169783/1000000)⟩, ⟨45, true, (144629/500000)⟩, ⟨148, true, (63401/250000)⟩, ⟨358, true, (124743/1000000)⟩, ⟨138, true, (133109/1000000)⟩, ⟨36, true, (2073/12500)⟩, ⟨34, false, (94601/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 10, [16, 69, 77, 70, 60], ⟨579, true, (112529/1000000)⟩⟩, ⟨.polynomial 90, [15, 73, 5, 13, 59], ⟨345, true, (32591/250000)⟩⟩, ⟨.polynomial 72, [38, 32, 80, 76, 41], ⟨236, false, (356829/1000000)⟩⟩, ⟨.polynomial 73, [57, 76, 79, 77, 35], ⟨236, true, (33281/250000)⟩⟩, ⟨.polynomial 75, [52, 74, 20, 17, 30], ⟨127, true, (141121/500000)⟩⟩, ⟨.polynomial 75, [53, 75, 21, 18, 51], ⟨357, true, (76687/250000)⟩⟩, ⟨.polynomial 13, [24, 76, 22, 77, 52], ⟨457, true, (36159/250000)⟩⟩, ⟨.polynomial 16, [84, 74, 16, 6, 38], ⟨279, true, (22781/125000)⟩⟩]
def state40 : List Endpoint := [⟨279, true, (22781/125000)⟩, ⟨457, true, (36159/250000)⟩, ⟨357, true, (76687/250000)⟩, ⟨127, true, (141121/500000)⟩, ⟨236, true, (33281/250000)⟩, ⟨236, false, (356829/1000000)⟩, ⟨345, true, (32591/250000)⟩, ⟨579, true, (112529/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [6, 62, 20, 4, 23, 86, 49], ⟨246, true, (5257/40000)⟩⟩, ⟨.polynomial 20, [23, 85, 79, 5, 22, 87, 35], ⟨126, true, (235039/1000000)⟩⟩, ⟨.polynomial 56, [12, 84, 35, 53, 93, 24, 52], ⟨56, true, (9207/40000)⟩⟩, ⟨.polynomial 22, [28, 84, 81, 7, 27, 85, 57], ⟨356, true, (7849/31250)⟩⟩, ⟨.polynomial 100, [57, 15, 16, 59, 91, 24, 54], ⟨258, true, (215819/1000000)⟩⟩, ⟨.polynomial 77, [27, 96, 32, 57, 56, 38, 77], ⟨146, true, (2589/12500)⟩⟩, ⟨.polynomial 58, [86, 27, 18, 85, 89, 84, 54], ⟨178, true, (44009/250000)⟩⟩, ⟨.polynomial 59, [25, 4, 93], ⟨25, true, (472041/1000000)⟩⟩]
def state41 : List Endpoint := [⟨25, true, (472041/1000000)⟩, ⟨178, true, (44009/250000)⟩, ⟨146, true, (2589/12500)⟩, ⟨258, true, (215819/1000000)⟩, ⟨356, true, (7849/31250)⟩, ⟨56, true, (9207/40000)⟩, ⟨126, true, (235039/1000000)⟩, ⟨246, true, (5257/40000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨25, true, (472041/1000000)⟩, ⟨178, true, (44009/250000)⟩, ⟨146, true, (2589/12500)⟩, ⟨258, true, (215819/1000000)⟩, ⟨356, true, (7849/31250)⟩, ⟨56, true, (9207/40000)⟩, ⟨126, true, (235039/1000000)⟩, ⟨246, true, (5257/40000)⟩, ⟨279, true, (22781/125000)⟩, ⟨457, true, (36159/250000)⟩, ⟨357, true, (76687/250000)⟩, ⟨127, true, (141121/500000)⟩, ⟨236, true, (33281/250000)⟩, ⟨236, false, (356829/1000000)⟩, ⟨345, true, (32591/250000)⟩, ⟨579, true, (112529/1000000)⟩, ⟨578, true, (4819/25000)⟩, ⟨245, true, (169783/1000000)⟩, ⟨358, true, (124743/1000000)⟩, ⟨36, true, (2073/12500)⟩, ⟨34, false, (94601/125000)⟩, ⟨123, true, (40429/200000)⟩, ⟨26, true, (74433/500000)⟩, ⟨137, true, (319563/1000000)⟩, ⟨257, true, (318981/1000000)⟩, ⟨15, true, (176249/500000)⟩, ⟨48, true, (35001/100000)⟩, ⟨17, true, (83249/500000)⟩, ⟨456, true, (21797/125000)⟩, ⟨257, false, (6654/15625)⟩, ⟨27, true, (55889/250000)⟩, ⟨456, false, (75877/200000)⟩, ⟨356, false, (199353/500000)⟩, ⟨567, true, (132981/1000000)⟩, ⟨156, true, (381267/1000000)⟩, ⟨346, true, (152207/1000000)⟩, ⟨237, true, (312369/1000000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 26, 29, 32, 35, 36, 40, 41, 43, 44, 45, 46, 54, 55, 60, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 26, [19, 63, 35], ⟨34, true, (411047/1000000)⟩⟩, ⟨.polynomial 60, [20, 6, 5], ⟨35, true, (647183/1000000)⟩⟩, ⟨.polynomial 79, [15, 60, 34], ⟨235, false, (132507/200000)⟩⟩, ⟨.polynomial 101, [39, 32, 13], ⟨235, true, (193261/1000000)⟩⟩, ⟨.polynomial 80, [16, 60, 57], ⟨237, true, (79781/250000)⟩⟩, ⟨.polynomial 92, [12, 11, 7], ⟨124, true, (35849/62500)⟩⟩, ⟨.polynomial 93, [64, 12, 40], ⟨125, true, (354653/500000)⟩⟩, ⟨.polynomial 61, [47, 31, 57], ⟨127, false, (1063/2500)⟩⟩]
def state42 : List Endpoint := [⟨127, false, (1063/2500)⟩, ⟨125, true, (354653/500000)⟩, ⟨124, true, (35849/62500)⟩, ⟨237, true, (79781/250000)⟩, ⟨235, true, (193261/1000000)⟩, ⟨235, false, (132507/200000)⟩, ⟨35, true, (647183/1000000)⟩, ⟨34, true, (411047/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 94, [43, 62, 10], ⟨134, true, (452327/1000000)⟩⟩, ⟨.polynomial 82, [13, 63, 43], ⟨135, true, (145087/200000)⟩⟩, ⟨.polynomial 33, [19, 61, 60], ⟨145, true, (82659/250000)⟩⟩, ⟨.polynomial 62, [61, 27, 12], ⟨158, true, (115449/250000)⟩⟩, ⟨.polynomial 63, [45, 27, 59], ⟨569, true, (33851/100000)⟩⟩, ⟨.polynomial 84, [17, 44], ⟨346, true, (158021/1000000)⟩⟩, ⟨.polynomial 37, [39], ⟨13, true, (176249/500000)⟩⟩, ⟨.polynomial 38, [4], ⟨134, false, (167341/250000)⟩⟩]
def state43 : List Endpoint := [⟨134, false, (167341/250000)⟩, ⟨13, true, (176249/500000)⟩, ⟨346, true, (158021/1000000)⟩, ⟨569, true, (33851/100000)⟩, ⟨158, true, (115449/250000)⟩, ⟨145, true, (82659/250000)⟩, ⟨135, true, (145087/200000)⟩, ⟨134, true, (452327/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 38, [7], ⟨145, false, (547673/1000000)⟩⟩, ⟨.polynomial 39, [31], ⟨135, false, (217409/250000)⟩⟩, ⟨.polynomial 39, [8], ⟨345, false, (54913/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [65, 26, 82, 41, 44, 12, 8], ⟨156, true, (192919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [66, 27, 83, 42, 82, 44, 29], ⟨567, true, (67299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 7, 84, 40, 48, 44, 72], ⟨167, true, (136187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 26, 27, 41, 48, 77, 74], ⟨468, true, (20831/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 73, 50, 85, 86, 51, 25], ⟨467, true, (129609/1000000)⟩⟩]
def state44 : List Endpoint := [⟨467, true, (129609/1000000)⟩, ⟨468, true, (20831/125000)⟩, ⟨167, true, (136187/1000000)⟩, ⟨567, true, (67299/500000)⟩, ⟨156, true, (192919/500000)⟩, ⟨345, false, (54913/200000)⟩, ⟨135, false, (217409/250000)⟩, ⟨145, false, (547673/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [64, 4, 30, 82, 64], ⟨126, false, (358343/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,3, true⟩, [65, 75, 36, 49, 90, 69, 68], ⟨37, false, (21447/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [66, 76, 37, 50, 47, 8], ⟨137, false, (104807/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [67, 77, 38, 51, 44, 16], ⟨457, true, (144839/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [68, 78, 39, 52, 31, 16], ⟨578, true, (199927/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [58, 8, 85, 87, 29, 59], ⟨26, true, (151907/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [59, 9, 86, 88, 87, 38], ⟨269, true, (95679/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [60, 10, 87, 89, 23, 81], ⟨167, false, (219177/1000000)⟩⟩]
def state45 : List Endpoint := [⟨167, false, (219177/1000000)⟩, ⟨269, true, (95679/500000)⟩, ⟨26, true, (151907/1000000)⟩, ⟨578, true, (199927/1000000)⟩, ⟨457, true, (144839/1000000)⟩, ⟨137, false, (104807/250000)⟩, ⟨37, false, (21447/31250)⟩, ⟨126, false, (358343/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [71, 19, 1, 90, 71], ⟨569, false, (468631/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 13, 87, 37, 31, 18], ⟨36, true, (85509/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [16, 14, 88, 38, 19, 59], ⟨16, true, (48523/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [17, 15, 89, 39, 17], ⟨356, false, (195399/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 16, 90, 40, 17, 19], ⟨456, false, (367933/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 87, 60, 47, 102, 37, 101], ⟨27, true, (46457/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [20, 88, 61, 48, 34, 78], ⟨257, false, (104837/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [21, 89, 62, 49, 21], ⟨357, false, (457073/1000000)⟩⟩]
def state46 : List Endpoint := [⟨357, false, (457073/1000000)⟩, ⟨257, false, (104837/250000)⟩, ⟨27, true, (46457/200000)⟩, ⟨456, false, (367933/1000000)⟩, ⟨356, false, (195399/500000)⟩, ⟨16, true, (48523/250000)⟩, ⟨36, true, (85509/500000)⟩, ⟨569, false, (468631/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨357, false, (457073/1000000)⟩, ⟨257, false, (104837/250000)⟩, ⟨27, true, (46457/200000)⟩, ⟨456, false, (367933/1000000)⟩, ⟨356, false, (195399/500000)⟩, ⟨16, true, (48523/250000)⟩, ⟨36, true, (85509/500000)⟩, ⟨569, false, (468631/1000000)⟩, ⟨167, false, (219177/1000000)⟩, ⟨269, true, (95679/500000)⟩, ⟨26, true, (151907/1000000)⟩, ⟨578, true, (199927/1000000)⟩, ⟨457, true, (144839/1000000)⟩, ⟨137, false, (104807/250000)⟩, ⟨37, false, (21447/31250)⟩, ⟨126, false, (358343/1000000)⟩, ⟨467, true, (129609/1000000)⟩, ⟨468, true, (20831/125000)⟩, ⟨167, true, (136187/1000000)⟩, ⟨567, true, (67299/500000)⟩, ⟨156, true, (192919/500000)⟩, ⟨345, false, (54913/200000)⟩, ⟨135, false, (217409/250000)⟩, ⟨145, false, (547673/1000000)⟩, ⟨134, false, (167341/250000)⟩, ⟨13, true, (176249/500000)⟩, ⟨346, true, (158021/1000000)⟩, ⟨145, true, (82659/250000)⟩, ⟨127, false, (1063/2500)⟩, ⟨124, true, (35849/62500)⟩, ⟨237, true, (79781/250000)⟩, ⟨235, true, (193261/1000000)⟩, ⟨235, false, (132507/200000)⟩, ⟨35, true, (647183/1000000)⟩, ⟨34, true, (411047/1000000)⟩, ⟨178, true, (44009/250000)⟩, ⟨146, true, (2589/12500)⟩, ⟨258, true, (215819/1000000)⟩, ⟨356, true, (7849/31250)⟩, ⟨56, true, (9207/40000)⟩, ⟨126, true, (235039/1000000)⟩, ⟨246, true, (5257/40000)⟩, ⟨345, true, (32591/250000)⟩, ⟨579, true, (112529/1000000)⟩, ⟨358, true, (124743/1000000)⟩, ⟨15, true, (176249/500000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 32, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 54, 55, 58, 65, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [13, 18, 61, 62, 42, 27, 12], ⟨456, true, (89001/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 59, 60, 13, 35, 34, 26], ⟨37, true, (1289/3125)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [9, 57, 45, 21, 47, 7, 71], ⟨17, true, (168771/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [10, 58, 46, 22, 68, 12], ⟨279, true, (183673/1000000)⟩⟩, ⟨.polynomial 85, [14, 43, 70], ⟨25, true, (237541/500000)⟩⟩, ⟨.polynomial 66, [11, 44, 43], ⟨35, true, (652361/1000000)⟩⟩, ⟨.polynomial 42, [77, 74, 23], ⟨48, true, (44081/125000)⟩⟩, ⟨.polynomial 43, [77, 4, 65], ⟨15, true, (354771/1000000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (354771/1000000)⟩, ⟨48, true, (44081/125000)⟩, ⟨35, true, (652361/1000000)⟩, ⟨25, true, (237541/500000)⟩, ⟨279, true, (183673/1000000)⟩, ⟨17, true, (168771/1000000)⟩, ⟨37, true, (1289/3125)⟩, ⟨456, true, (89001/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 86, [49, 72, 24], ⟨247, true, (177017/500000)⟩⟩, ⟨.polynomial 95, [75, 49, 29], ⟨125, true, (713877/1000000)⟩⟩, ⟨.polynomial 45, [76, 74, 29], ⟨257, true, (160299/500000)⟩⟩, ⟨.polynomial 96, [37, 73, 47], ⟨134, true, (458141/1000000)⟩⟩, ⟨.polynomial 88, [50, 74, 32], ⟨135, true, (365003/500000)⟩⟩, ⟨.polynomial 46, [75, 74, 31], ⟨137, true, (322187/1000000)⟩⟩, ⟨.polynomial 47, [26, 73, 72], ⟨145, true, (330839/1000000)⟩⟩, ⟨.polynomial 67, [73, 26, 50], ⟨158, true, (468963/1000000)⟩⟩]
def state48 : List Endpoint := [⟨158, true, (468963/1000000)⟩, ⟨145, true, (330839/1000000)⟩, ⟨137, true, (322187/1000000)⟩, ⟨135, true, (365003/500000)⟩, ⟨134, true, (458141/1000000)⟩, ⟨257, true, (160299/500000)⟩, ⟨125, true, (713877/1000000)⟩, ⟨247, true, (177017/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 89, [11, 80, 18, 82, 17], ⟨26, true, (78437/500000)⟩⟩, ⟨.polynomial 7, [83, 13, 82, 81, 18], ⟨269, true, (48661/250000)⟩⟩, ⟨.polynomial 48, [91, 4, 43, 48, 32], ⟨123, true, (103783/500000)⟩⟩, ⟨.polynomial 68, [71, 43, 44, 61, 6], ⟨34, false, (148147/200000)⟩⟩, ⟨.polynomial 97, [14, 82, 45, 58, 42], ⟨36, true, (42893/250000)⟩⟩, ⟨.polynomial 8, [2, 65, 88, 8, 53], ⟨138, true, (141551/1000000)⟩⟩, ⟨.polynomial 49, [64, 0, 85, 9, 46], ⟨358, true, (128993/1000000)⟩⟩, ⟨.polynomial 98, [11, 83, 86, 8, 44], ⟨148, true, (267241/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (267241/1000000)⟩, ⟨358, true, (128993/1000000)⟩, ⟨138, true, (141551/1000000)⟩, ⟨36, true, (42893/250000)⟩, ⟨34, false, (148147/200000)⟩, ⟨123, true, (103783/500000)⟩, ⟨269, true, (48661/250000)⟩, ⟨26, true, (78437/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [18, 9, 16, 66, 46], ⟨45, true, (150681/500000)⟩⟩, ⟨.polynomial 99, [56, 10, 15, 67, 47], ⟨245, true, (180537/1000000)⟩⟩, ⟨.polynomial 52, [15, 10, 63, 84, 75], ⟨578, true, (203563/1000000)⟩⟩, ⟨.polynomial 10, [16, 84, 92, 85, 76], ⟨579, true, (28177/250000)⟩⟩, ⟨.polynomial 90, [15, 88, 5, 13, 75], ⟨345, true, (66783/500000)⟩⟩, ⟨.polynomial 53, [54, 87, 21, 15, 51], ⟨17, true, (169133/1000000)⟩⟩, ⟨.polynomial 72, [45, 34, 96, 92, 50], ⟨236, false, (170267/500000)⟩⟩, ⟨.polynomial 73, [71, 92, 95, 93, 39], ⟨236, true, (139191/1000000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (139191/1000000)⟩, ⟨236, false, (170267/500000)⟩, ⟨17, true, (169133/1000000)⟩, ⟨345, true, (66783/500000)⟩, ⟨579, true, (28177/250000)⟩, ⟨578, true, (203563/1000000)⟩, ⟨245, true, (180537/1000000)⟩, ⟨45, true, (150681/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨236, true, (139191/1000000)⟩, ⟨236, false, (170267/500000)⟩, ⟨17, true, (169133/1000000)⟩, ⟨345, true, (66783/500000)⟩, ⟨579, true, (28177/250000)⟩, ⟨578, true, (203563/1000000)⟩, ⟨245, true, (180537/1000000)⟩, ⟨45, true, (150681/500000)⟩, ⟨148, true, (267241/1000000)⟩, ⟨358, true, (128993/1000000)⟩, ⟨36, true, (42893/250000)⟩, ⟨34, false, (148147/200000)⟩, ⟨123, true, (103783/500000)⟩, ⟨269, true, (48661/250000)⟩, ⟨26, true, (78437/500000)⟩, ⟨145, true, (330839/1000000)⟩, ⟨137, true, (322187/1000000)⟩, ⟨135, true, (365003/500000)⟩, ⟨134, true, (458141/1000000)⟩, ⟨257, true, (160299/500000)⟩, ⟨125, true, (713877/1000000)⟩, ⟨247, true, (177017/500000)⟩, ⟨15, true, (354771/1000000)⟩, ⟨48, true, (44081/125000)⟩, ⟨37, true, (1289/3125)⟩, ⟨456, true, (89001/500000)⟩, ⟨357, false, (457073/1000000)⟩, ⟨257, false, (104837/250000)⟩, ⟨27, true, (46457/200000)⟩, ⟨456, false, (367933/1000000)⟩, ⟨356, false, (195399/500000)⟩, ⟨569, false, (468631/1000000)⟩, ⟨126, false, (358343/1000000)⟩, ⟨167, true, (136187/1000000)⟩, ⟨156, true, (192919/500000)⟩, ⟨345, false, (54913/200000)⟩, ⟨135, false, (217409/250000)⟩, ⟨134, false, (167341/250000)⟩, ⟨13, true, (176249/500000)⟩, ⟨346, true, (158021/1000000)⟩, ⟨127, false, (1063/2500)⟩, ⟨124, true, (35849/62500)⟩, ⟨237, true, (79781/250000)⟩, ⟨235, true, (193261/1000000)⟩, ⟨126, true, (235039/1000000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 34, 35, 36, 39, 47, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 72, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 102, [65, 33, 63, 34, 32], ⟨567, true, (3387/25000)⟩⟩, ⟨.polynomial 75, [43, 58, 20, 17, 27], ⟨127, true, (145459/500000)⟩⟩, ⟨.polynomial 75, [44, 59, 21, 18, 42], ⟨357, true, (12509/40000)⟩⟩, ⟨.polynomial 13, [24, 60, 22, 61, 43], ⟨457, true, (29511/200000)⟩⟩, ⟨.polynomial 16, [68, 58, 17, 8, 35], ⟨279, true, (184537/1000000)⟩⟩, ⟨.polynomial 19, [8, 49, 20, 5, 23, 70, 41], ⟨246, true, (69023/500000)⟩⟩, ⟨.polynomial 20, [23, 69, 63, 6, 22, 71, 32], ⟨126, true, (242409/1000000)⟩⟩, ⟨.polynomial 56, [14, 68, 32, 45, 77, 24, 44], ⟨56, true, (118517/500000)⟩⟩]
def state51 : List Endpoint := [⟨56, true, (118517/500000)⟩, ⟨126, true, (242409/1000000)⟩, ⟨246, true, (69023/500000)⟩, ⟨279, true, (184537/1000000)⟩, ⟨457, true, (29511/200000)⟩, ⟨357, true, (12509/40000)⟩, ⟨127, true, (145459/500000)⟩, ⟨567, true, (3387/25000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 57, [0, 24, 7, 46, 77, 69, 44], ⟨67, true, (76339/500000)⟩⟩, ⟨.polynomial 22, [29, 69, 66, 9, 28, 70, 49], ⟨356, true, (4011/15625)⟩⟩, ⟨.polynomial 100, [53, 18, 19, 51, 76, 25, 47], ⟨258, true, (11683/50000)⟩⟩, ⟨.polynomial 77, [28, 81, 33, 50, 49, 36, 62], ⟨146, true, (53251/250000)⟩⟩, ⟨.polynomial 103, [9, 82, 81, 51, 36, 37, 63], ⟨467, true, (33429/250000)⟩⟩, ⟨.polynomial 58, [72, 29, 22, 71, 75, 70, 48], ⟨178, true, (184323/1000000)⟩⟩, ⟨.polynomial 59, [28, 6, 79], ⟨25, true, (121727/250000)⟩⟩, ⟨.polynomial 60, [25, 7, 5], ⟨35, true, (66531/100000)⟩⟩]
def state52 : List Endpoint := [⟨35, true, (66531/100000)⟩, ⟨25, true, (121727/250000)⟩, ⟨178, true, (184323/1000000)⟩, ⟨467, true, (33429/250000)⟩, ⟨146, true, (53251/250000)⟩, ⟨258, true, (11683/50000)⟩, ⟨356, true, (4011/15625)⟩, ⟨67, true, (76339/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 27, [85, 18, 73], ⟨15, true, (355133/1000000)⟩⟩, ⟨.polynomial 79, [18, 82, 47], ⟨235, false, (159583/250000)⟩⟩, ⟨.polynomial 101, [60, 45, 15], ⟨235, true, (212501/1000000)⟩⟩, ⟨.polynomial 80, [19, 82, 79], ⟨237, true, (325191/1000000)⟩⟩, ⟨.polynomial 92, [14, 13, 8], ⟨124, true, (593459/1000000)⟩⟩, ⟨.polynomial 104, [15, 84, 8], ⟨247, true, (182381/500000)⟩⟩, ⟨.polynomial 93, [87, 15, 56], ⟨125, true, (721247/1000000)⟩⟩, ⟨.polynomial 93, [71, 88, 16], ⟨156, false, (125443/250000)⟩⟩]
def state53 : List Endpoint := [⟨156, false, (125443/250000)⟩, ⟨125, true, (721247/1000000)⟩, ⟨247, true, (182381/500000)⟩, ⟨124, true, (593459/1000000)⟩, ⟨237, true, (325191/1000000)⟩, ⟨235, true, (212501/1000000)⟩, ⟨235, false, (159583/250000)⟩, ⟨15, true, (355133/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 29, [89, 87, 23], ⟨257, true, (8037/25000)⟩⟩, ⟨.polynomial 94, [64, 86, 13], ⟨134, true, (18561/40000)⟩⟩, ⟨.polynomial 82, [16, 87, 60], ⟨135, true, (367771/500000)⟩⟩, ⟨.polynomial 33, [23, 85, 84], ⟨145, true, (66711/200000)⟩⟩, ⟨.polynomial 62, [85, 33, 14], ⟨158, true, (240443/500000)⟩⟩, ⟨.polynomial 63, [28, 33, 83], ⟨569, true, (85297/250000)⟩⟩, ⟨.polynomial 84, [20, 59], ⟨346, true, (164377/1000000)⟩⟩, ⟨.polynomial 37, [14], ⟨13, true, (355133/1000000)⟩⟩]
def state54 : List Endpoint := [⟨13, true, (355133/1000000)⟩, ⟨346, true, (164377/1000000)⟩, ⟨569, true, (85297/250000)⟩, ⟨158, true, (240443/500000)⟩, ⟨145, true, (66711/200000)⟩, ⟨135, true, (367771/500000)⟩, ⟨134, true, (18561/40000)⟩, ⟨257, true, (8037/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨13, true, (355133/1000000)⟩, ⟨346, true, (164377/1000000)⟩, ⟨569, true, (85297/250000)⟩, ⟨158, true, (240443/500000)⟩, ⟨145, true, (66711/200000)⟩, ⟨135, true, (367771/500000)⟩, ⟨134, true, (18561/40000)⟩, ⟨257, true, (8037/25000)⟩, ⟨156, false, (125443/250000)⟩, ⟨125, true, (721247/1000000)⟩, ⟨247, true, (182381/500000)⟩, ⟨124, true, (593459/1000000)⟩, ⟨237, true, (325191/1000000)⟩, ⟨235, true, (212501/1000000)⟩, ⟨235, false, (159583/250000)⟩, ⟨15, true, (355133/1000000)⟩, ⟨35, true, (66531/100000)⟩, ⟨25, true, (121727/250000)⟩, ⟨178, true, (184323/1000000)⟩, ⟨146, true, (53251/250000)⟩, ⟨258, true, (11683/50000)⟩, ⟨356, true, (4011/15625)⟩, ⟨67, true, (76339/500000)⟩, ⟨56, true, (118517/500000)⟩, ⟨126, true, (242409/1000000)⟩, ⟨246, true, (69023/500000)⟩, ⟨279, true, (184537/1000000)⟩, ⟨457, true, (29511/200000)⟩, ⟨357, true, (12509/40000)⟩, ⟨127, true, (145459/500000)⟩, ⟨17, true, (169133/1000000)⟩, ⟨345, true, (66783/500000)⟩, ⟨245, true, (180537/1000000)⟩, ⟨358, true, (128993/1000000)⟩, ⟨36, true, (42893/250000)⟩, ⟨34, false, (148147/200000)⟩, ⟨123, true, (103783/500000)⟩, ⟨26, true, (78437/500000)⟩, ⟨137, true, (322187/1000000)⟩, ⟨48, true, (44081/125000)⟩, ⟨257, false, (104837/250000)⟩, ⟨27, true, (46457/200000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 38, 41, 42, 43, 44, 46, 48, 55, 59, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 38, [4], ⟨134, false, (133289/200000)⟩⟩, ⟨.polynomial 38, [7], ⟨145, false, (21439/40000)⟩⟩, ⟨.polynomial 39, [33], ⟨135, false, (433217/500000)⟩⟩, ⟨.polynomial 39, [8], ⟨345, false, (132229/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [54, 29, 71, 41, 19, 13, 8], ⟨156, true, (195063/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [55, 30, 72, 42, 71, 12, 32], ⟨567, true, (68099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 7, 73, 40, 36, 44, 61], ⟨167, true, (138669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 28, 30, 41, 46, 66, 63], ⟨468, true, (42261/250000)⟩⟩]
def state55 : List Endpoint := [⟨468, true, (42261/250000)⟩, ⟨167, true, (138669/1000000)⟩, ⟨567, true, (68099/500000)⟩, ⟨156, true, (195063/500000)⟩, ⟨345, false, (132229/500000)⟩, ⟨135, false, (433217/500000)⟩, ⟨145, false, (21439/40000)⟩, ⟨134, false, (133289/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [53, 3, 32, 70, 53], ⟨126, false, (70811/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,3, true⟩, [54, 63, 38, 16, 78, 57, 56], ⟨37, false, (342829/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [55, 64, 39, 17, 55], ⟨127, false, (422701/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [56, 65, 40, 18, 47, 8], ⟨137, false, (414413/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [57, 66, 41, 19, 44, 16], ⟨457, true, (148141/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [58, 67, 42, 20, 33, 16], ⟨578, true, (105309/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [59, 68, 43, 21, 75, 67], ⟨579, true, (56403/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,2, false⟩, [55, 9, 75, 77, 32, 56], ⟨26, true, (159497/1000000)⟩⟩]
def state56 : List Endpoint := [⟨26, true, (159497/1000000)⟩, ⟨579, true, (56403/500000)⟩, ⟨578, true, (105309/500000)⟩, ⟨457, true, (148141/1000000)⟩, ⟨137, false, (414413/1000000)⟩, ⟨127, false, (422701/1000000)⟩, ⟨37, false, (342829/500000)⟩, ⟨126, false, (70811/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [56, 10, 76, 78, 77, 42], ⟨269, true, (38967/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [57, 11, 77, 79, 6, 71], ⟨167, false, (214589/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [62, 20, 1, 80, 62], ⟨569, false, (232577/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [16, 14, 77, 40, 35, 19], ⟨36, true, (176629/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [17, 15, 78, 41, 20, 35], ⟨16, true, (198023/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [18, 16, 79, 42, 18], ⟨356, false, (95827/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [19, 17, 80, 43, 18, 20], ⟨456, false, (356191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 77, 61, 51, 92, 40, 91], ⟨27, true, (59869/250000)⟩⟩]
def state57 : List Endpoint := [⟨27, true, (59869/250000)⟩, ⟨456, false, (356191/1000000)⟩, ⟨356, false, (95827/250000)⟩, ⟨16, true, (198023/1000000)⟩, ⟨36, true, (176629/1000000)⟩, ⟨569, false, (232577/500000)⟩, ⟨167, false, (214589/1000000)⟩, ⟨269, true, (38967/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [21, 78, 62, 52, 37, 69], ⟨257, false, (413203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [22, 79, 63, 53, 22], ⟨357, false, (451247/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [14, 19, 83, 84, 57, 30, 13], ⟨456, true, (181717/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [8, 78, 12, 21, 42, 6, 92], ⟨17, true, (85439/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [9, 79, 13, 22, 89, 11], ⟨279, true, (46501/250000)⟩⟩, ⟨.polynomial 85, [13, 52, 91], ⟨25, true, (489531/1000000)⟩⟩, ⟨.polynomial 66, [10, 53, 51], ⟨35, true, (670367/1000000)⟩⟩, ⟨.polynomial 105, [11, 53, 88], ⟨37, true, (422307/1000000)⟩⟩]
def state58 : List Endpoint := [⟨37, true, (422307/1000000)⟩, ⟨35, true, (670367/1000000)⟩, ⟨25, true, (489531/1000000)⟩, ⟨279, true, (46501/250000)⟩, ⟨17, true, (85439/500000)⟩, ⟨456, true, (181717/1000000)⟩, ⟨357, false, (451247/1000000)⟩, ⟨257, false, (413203/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨37, true, (422307/1000000)⟩, ⟨35, true, (670367/1000000)⟩, ⟨25, true, (489531/1000000)⟩, ⟨279, true, (46501/250000)⟩, ⟨17, true, (85439/500000)⟩, ⟨456, true, (181717/1000000)⟩, ⟨357, false, (451247/1000000)⟩, ⟨257, false, (413203/1000000)⟩, ⟨27, true, (59869/250000)⟩, ⟨456, false, (356191/1000000)⟩, ⟨356, false, (95827/250000)⟩, ⟨167, false, (214589/1000000)⟩, ⟨578, true, (105309/500000)⟩, ⟨457, true, (148141/1000000)⟩, ⟨127, false, (422701/1000000)⟩, ⟨37, false, (342829/500000)⟩, ⟨126, false, (70811/200000)⟩, ⟨468, true, (42261/250000)⟩, ⟨167, true, (138669/1000000)⟩, ⟨567, true, (68099/500000)⟩, ⟨156, true, (195063/500000)⟩, ⟨345, false, (132229/500000)⟩, ⟨135, false, (433217/500000)⟩, ⟨134, false, (133289/200000)⟩, ⟨13, true, (355133/1000000)⟩, ⟨346, true, (164377/1000000)⟩, ⟨156, false, (125443/250000)⟩, ⟨247, true, (182381/500000)⟩, ⟨124, true, (593459/1000000)⟩, ⟨237, true, (325191/1000000)⟩, ⟨235, true, (212501/1000000)⟩, ⟨235, false, (159583/250000)⟩, ⟨178, true, (184323/1000000)⟩, ⟨146, true, (53251/250000)⟩, ⟨258, true, (11683/50000)⟩, ⟨356, true, (4011/15625)⟩, ⟨126, true, (242409/1000000)⟩, ⟨345, true, (66783/500000)⟩, ⟨358, true, (128993/1000000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 40, 42, 43, 44, 45, 46, 50, 51, 52, 53, 56, 63, 65, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 42, [63, 60, 17], ⟨48, true, (88761/250000)⟩⟩, ⟨.polynomial 43, [63, 5, 51], ⟨15, true, (178439/500000)⟩⟩, ⟨.polynomial 95, [60, 38, 22], ⟨125, true, (145107/200000)⟩⟩, ⟨.polynomial 45, [61, 59, 22], ⟨257, true, (161099/500000)⟩⟩, ⟨.polynomial 96, [29, 58, 37], ⟨134, true, (470381/1000000)⟩⟩, ⟨.polynomial 88, [40, 59, 25], ⟨135, true, (73983/100000)⟩⟩, ⟨.polynomial 46, [60, 59, 24], ⟨137, true, (324669/1000000)⟩⟩, ⟨.polynomial 47, [20, 58, 57], ⟨145, true, (334141/1000000)⟩⟩]
def state59 : List Endpoint := [⟨145, true, (334141/1000000)⟩, ⟨137, true, (324669/1000000)⟩, ⟨135, true, (73983/100000)⟩, ⟨134, true, (470381/1000000)⟩, ⟨257, true, (161099/500000)⟩, ⟨125, true, (145107/200000)⟩, ⟨15, true, (178439/500000)⟩, ⟨48, true, (88761/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 67, [58, 20, 40], ⟨158, true, (487941/1000000)⟩⟩, ⟨.polynomial 89, [11, 65, 17, 67, 16], ⟨26, true, (82039/500000)⟩⟩, ⟨.polynomial 7, [68, 13, 67, 66, 17], ⟨269, true, (198063/1000000)⟩⟩, ⟨.polynomial 48, [76, 4, 35, 40, 26], ⟨123, true, (212467/1000000)⟩⟩, ⟨.polynomial 68, [56, 35, 36, 49, 6], ⟨34, false, (725439/1000000)⟩⟩, ⟨.polynomial 97, [14, 67, 37, 48, 35], ⟨36, true, (44293/250000)⟩⟩, ⟨.polynomial 8, [2, 52, 73, 8, 45], ⟨138, true, (75361/500000)⟩⟩, ⟨.polynomial 49, [52, 0, 70, 9, 38], ⟨358, true, (133447/1000000)⟩⟩]
def state60 : List Endpoint := [⟨358, true, (133447/1000000)⟩, ⟨138, true, (75361/500000)⟩, ⟨36, true, (44293/250000)⟩, ⟨34, false, (725439/1000000)⟩, ⟨123, true, (212467/1000000)⟩, ⟨269, true, (198063/1000000)⟩, ⟨26, true, (82039/500000)⟩, ⟨158, true, (487941/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 98, [11, 68, 71, 8, 37], ⟨148, true, (7073/25000)⟩⟩, ⟨.polynomial 50, [18, 9, 15, 54, 39], ⟨45, true, (156771/500000)⟩⟩, ⟨.polynomial 99, [48, 10, 15, 55, 40], ⟨245, true, (48449/250000)⟩⟩, ⟨.polynomial 52, [15, 10, 53, 69, 61], ⟨578, true, (106873/500000)⟩⟩, ⟨.polynomial 10, [16, 69, 77, 70, 62], ⟨579, true, (56443/500000)⟩⟩, ⟨.polynomial 90, [15, 73, 5, 13, 61], ⟨345, true, (68491/500000)⟩⟩, ⟨.polynomial 53, [46, 72, 20, 15, 44], ⟨17, true, (171847/1000000)⟩⟩, ⟨.polynomial 72, [39, 33, 81, 77, 43], ⟨236, false, (162849/500000)⟩⟩]
def state61 : List Endpoint := [⟨236, false, (162849/500000)⟩, ⟨17, true, (171847/1000000)⟩, ⟨345, true, (68491/500000)⟩, ⟨579, true, (56443/500000)⟩, ⟨578, true, (106873/500000)⟩, ⟨245, true, (48449/250000)⟩, ⟨45, true, (156771/500000)⟩, ⟨148, true, (7073/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 73, [60, 77, 80, 78, 35], ⟨236, true, (145361/1000000)⟩⟩, ⟨.polynomial 102, [83, 43, 81, 45, 41], ⟨567, true, (138899/1000000)⟩⟩, ⟨.polynomial 75, [55, 76, 22, 19, 32], ⟨127, true, (298839/1000000)⟩⟩, ⟨.polynomial 75, [56, 77, 23, 20, 41], ⟨357, true, (15951/50000)⟩⟩, ⟨.polynomial 13, [55, 78, 24, 79, 42], ⟨457, true, (7557/50000)⟩⟩, ⟨.polynomial 19, [7, 65, 21, 4, 24, 87, 51], ⟨246, true, (18109/125000)⟩⟩, ⟨.polynomial 20, [24, 86, 80, 5, 23, 88, 36], ⟨126, true, (124673/500000)⟩⟩, ⟨.polynomial 56, [13, 85, 36, 55, 94, 25, 54], ⟨56, true, (243827/1000000)⟩⟩]
def state62 : List Endpoint := [⟨56, true, (243827/1000000)⟩, ⟨126, true, (124673/500000)⟩, ⟨246, true, (18109/125000)⟩, ⟨457, true, (7557/50000)⟩, ⟨357, true, (15951/50000)⟩, ⟨127, true, (298839/1000000)⟩, ⟨567, true, (138899/1000000)⟩, ⟨236, true, (145361/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 22, [29, 85, 82, 7, 28, 86, 46], ⟨356, true, (8203/31250)⟩⟩, ⟨.polynomial 100, [63, 16, 17, 61, 92, 25, 56], ⟨258, true, (255671/1000000)⟩⟩, ⟨.polynomial 77, [28, 97, 32, 59, 58, 39, 78], ⟨146, true, (43811/200000)⟩⟩, ⟨.polynomial 103, [7, 98, 97, 60, 35, 40, 79], ⟨467, true, (34711/250000)⟩⟩, ⟨.polynomial 106, [92, 85, 83, 33, 25, 86, 62], ⟨279, true, (188419/1000000)⟩⟩, ⟨.polynomial 58, [89, 30, 21, 88, 92, 87, 58], ⟨178, true, (96903/500000)⟩⟩, ⟨.polynomial 60, [24, 6, 5], ⟨35, true, (136699/200000)⟩⟩, ⟨.polynomial 27, [101, 16, 89], ⟨15, true, (357847/1000000)⟩⟩]
def state63 : List Endpoint := [⟨15, true, (357847/1000000)⟩, ⟨35, true, (136699/200000)⟩, ⟨178, true, (96903/500000)⟩, ⟨279, true, (188419/1000000)⟩, ⟨467, true, (34711/250000)⟩, ⟨146, true, (43811/200000)⟩, ⟨258, true, (255671/1000000)⟩, ⟨356, true, (8203/31250)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨15, true, (357847/1000000)⟩, ⟨35, true, (136699/200000)⟩, ⟨178, true, (96903/500000)⟩, ⟨279, true, (188419/1000000)⟩, ⟨467, true, (34711/250000)⟩, ⟨146, true, (43811/200000)⟩, ⟨258, true, (255671/1000000)⟩, ⟨356, true, (8203/31250)⟩, ⟨56, true, (243827/1000000)⟩, ⟨126, true, (124673/500000)⟩, ⟨246, true, (18109/125000)⟩, ⟨457, true, (7557/50000)⟩, ⟨357, true, (15951/50000)⟩, ⟨127, true, (298839/1000000)⟩, ⟨567, true, (138899/1000000)⟩, ⟨236, true, (145361/1000000)⟩, ⟨236, false, (162849/500000)⟩, ⟨17, true, (171847/1000000)⟩, ⟨345, true, (68491/500000)⟩, ⟨579, true, (56443/500000)⟩, ⟨578, true, (106873/500000)⟩, ⟨245, true, (48449/250000)⟩, ⟨358, true, (133447/1000000)⟩, ⟨36, true, (44293/250000)⟩, ⟨34, false, (725439/1000000)⟩, ⟨123, true, (212467/1000000)⟩, ⟨26, true, (82039/500000)⟩, ⟨137, true, (324669/1000000)⟩, ⟨48, true, (88761/250000)⟩, ⟨257, false, (413203/1000000)⟩, ⟨456, false, (356191/1000000)⟩, ⟨356, false, (95827/250000)⟩, ⟨156, true, (195063/500000)⟩, ⟨346, true, (164377/1000000)⟩, ⟨237, true, (325191/1000000)⟩, ⟨245, false, (163491/250000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 30, 33, 39, 47, 49, 50, 60, 65, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 79, [16, 54, 31], ⟨235, false, (308003/500000)⟩⟩, ⟨.polynomial 101, [35, 30, 13], ⟨235, true, (7219/31250)⟩⟩, ⟨.polynomial 80, [17, 54, 51], ⟨237, true, (331361/1000000)⟩⟩, ⟨.polynomial 92, [13, 12, 8], ⟨124, true, (613273/1000000)⟩⟩, ⟨.polynomial 104, [14, 56, 8], ⟨247, true, (94179/250000)⟩⟩, ⟨.polynomial 93, [59, 14, 37], ⟨125, true, (91559/125000)⟩⟩, ⟨.polynomial 93, [44, 60, 15], ⟨156, false, (98967/200000)⟩⟩, ⟨.polynomial 29, [61, 59, 21], ⟨257, true, (324899/1000000)⟩⟩]
def state64 : List Endpoint := [⟨257, true, (324899/1000000)⟩, ⟨156, false, (98967/200000)⟩, ⟨125, true, (91559/125000)⟩, ⟨247, true, (94179/250000)⟩, ⟨124, true, (613273/1000000)⟩, ⟨237, true, (331361/1000000)⟩, ⟨235, true, (7219/31250)⟩, ⟨235, false, (308003/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 94, [41, 58, 13], ⟨134, true, (29777/62500)⟩⟩, ⟨.polynomial 82, [16, 59, 41], ⟨135, true, (372811/500000)⟩⟩, ⟨.polynomial 33, [21, 57, 56], ⟨145, true, (16857/50000)⟩⟩, ⟨.polynomial 62, [57, 31, 13], ⟨158, true, (62569/125000)⟩⟩, ⟨.polynomial 63, [26, 31, 55], ⟨569, true, (68957/200000)⟩⟩, ⟨.polynomial 84, [20, 43], ⟨346, true, (171099/1000000)⟩⟩, ⟨.polynomial 37, [14], ⟨13, true, (357847/1000000)⟩⟩, ⟨.polynomial 38, [4], ⟨134, false, (33143/50000)⟩⟩]
def state65 : List Endpoint := [⟨134, false, (33143/50000)⟩, ⟨13, true, (357847/1000000)⟩, ⟨346, true, (171099/1000000)⟩, ⟨569, true, (68957/200000)⟩, ⟨158, true, (62569/125000)⟩, ⟨145, true, (16857/50000)⟩, ⟨135, true, (372811/500000)⟩, ⟨134, true, (29777/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 38, [7], ⟨145, false, (32723/62500)⟩⟩, ⟨.polynomial 39, [35], ⟨135, false, (431509/500000)⟩⟩, ⟨.polynomial 39, [8], ⟨345, false, (127189/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [61, 29, 78, 45, 19, 13, 8], ⟨156, true, (394771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [44, 6, 79, 43, 37, 47, 67], ⟨167, true, (8831/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 28, 29, 44, 49, 72, 69], ⟨468, true, (85739/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [60, 2, 31, 76, 60], ⟨126, false, (34941/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [61, 69, 36, 15, 61], ⟨127, false, (209641/500000)⟩⟩]
def state66 : List Endpoint := [⟨127, false, (209641/500000)⟩, ⟨126, false, (34941/100000)⟩, ⟨468, true, (85739/500000)⟩, ⟨167, true, (8831/62500)⟩, ⟨156, true, (394771/1000000)⟩, ⟨345, false, (127189/500000)⟩, ⟨135, false, (431509/500000)⟩, ⟨145, false, (32723/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [62, 70, 37, 16, 49, 6], ⟨137, false, (20431/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [63, 71, 38, 17, 46, 14], ⟨457, true, (152367/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [64, 72, 39, 18, 32, 14], ⟨578, true, (222659/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [65, 73, 40, 19, 80, 72], ⟨579, true, (56593/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [57, 42, 80, 82, 81, 31], ⟨269, true, (99303/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [58, 43, 81, 83, 5, 75], ⟨167, false, (104807/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,9, true⟩, [67, 17, 1, 84, 67], ⟨569, false, (461383/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [13, 11, 81, 38, 32, 16], ⟨36, true, (182497/1000000)⟩⟩]
def state67 : List Endpoint := [⟨36, true, (182497/1000000)⟩, ⟨569, false, (461383/1000000)⟩, ⟨167, false, (104807/500000)⟩, ⟨269, true, (99303/500000)⟩, ⟨579, true, (56593/500000)⟩, ⟨578, true, (222659/1000000)⟩, ⟨457, true, (152367/1000000)⟩, ⟨137, false, (20431/50000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [14, 12, 82, 39, 17, 32], ⟨16, true, (50563/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [15, 13, 83, 40, 15], ⟨356, false, (375247/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 14, 84, 41, 15, 17], ⟨456, false, (86003/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [17, 81, 62, 47, 33, 73], ⟨257, false, (407123/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [18, 82, 63, 48, 18], ⟨357, false, (445349/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,1, false⟩, [12, 16, 86, 87, 12], ⟨136, false, (43581/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [13, 17, 87, 88, 56, 27, 12], ⟨456, true, (93019/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [22, 85, 86, 13, 74, 78], ⟨247, false, (340639/500000)⟩⟩]
def state68 : List Endpoint := [⟨247, false, (340639/500000)⟩, ⟨456, true, (93019/500000)⟩, ⟨136, false, (43581/250000)⟩, ⟨357, false, (445349/1000000)⟩, ⟨257, false, (407123/1000000)⟩, ⟨456, false, (86003/250000)⟩, ⟨356, false, (375247/1000000)⟩, ⟨16, true, (50563/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨247, false, (340639/500000)⟩, ⟨456, true, (93019/500000)⟩, ⟨136, false, (43581/250000)⟩, ⟨357, false, (445349/1000000)⟩, ⟨257, false, (407123/1000000)⟩, ⟨456, false, (86003/250000)⟩, ⟨356, false, (375247/1000000)⟩, ⟨16, true, (50563/250000)⟩, ⟨36, true, (182497/1000000)⟩, ⟨569, false, (461383/1000000)⟩, ⟨167, false, (104807/500000)⟩, ⟨269, true, (99303/500000)⟩, ⟨579, true, (56593/500000)⟩, ⟨578, true, (222659/1000000)⟩, ⟨457, true, (152367/1000000)⟩, ⟨127, false, (209641/500000)⟩, ⟨126, false, (34941/100000)⟩, ⟨468, true, (85739/500000)⟩, ⟨167, true, (8831/62500)⟩, ⟨156, true, (394771/1000000)⟩, ⟨345, false, (127189/500000)⟩, ⟨135, false, (431509/500000)⟩, ⟨134, false, (33143/50000)⟩, ⟨13, true, (357847/1000000)⟩, ⟨346, true, (171099/1000000)⟩, ⟨257, true, (324899/1000000)⟩, ⟨156, false, (98967/200000)⟩, ⟨247, true, (94179/250000)⟩, ⟨124, true, (613273/1000000)⟩, ⟨237, true, (331361/1000000)⟩, ⟨235, true, (7219/31250)⟩, ⟨235, false, (308003/500000)⟩, ⟨15, true, (357847/1000000)⟩, ⟨178, true, (96903/500000)⟩, ⟨146, true, (43811/200000)⟩, ⟨356, true, (8203/31250)⟩, ⟨56, true, (243827/1000000)⟩, ⟨126, true, (124673/500000)⟩, ⟨567, true, (138899/1000000)⟩, ⟨345, true, (68491/500000)⟩, ⟨358, true, (133447/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 32, 33, 35, 36, 37, 38, 39, 40, 42, 45, 47, 48, 49, 54, 58, 62, 76, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [9, 46, 12, 38, 32, 7, 60], ⟨17, true, (86593/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,9, true⟩, [10, 47, 13, 39, 57, 12], ⟨279, true, (188609/1000000)⟩⟩, ⟨.polynomial 66, [10, 38, 37], ⟨35, true, (34441/50000)⟩⟩, ⟨.polynomial 42, [65, 62, 20], ⟨48, true, (178739/500000)⟩⟩, ⟨.polynomial 43, [65, 3, 53], ⟨15, true, (179593/500000)⟩⟩, ⟨.polynomial 95, [62, 42, 24], ⟨125, true, (737117/1000000)⟩⟩, ⟨.polynomial 96, [30, 59, 40], ⟨134, true, (241577/500000)⟩⟩, ⟨.polynomial 88, [42, 60, 26], ⟨135, true, (750267/1000000)⟩⟩]
def state69 : List Endpoint := [⟨135, true, (750267/1000000)⟩, ⟨134, true, (241577/500000)⟩, ⟨125, true, (737117/1000000)⟩, ⟨15, true, (179593/500000)⟩, ⟨48, true, (178739/500000)⟩, ⟨35, true, (34441/50000)⟩, ⟨279, true, (188609/1000000)⟩, ⟨17, true, (86593/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 46, [61, 60, 26], ⟨137, true, (5114/15625)⟩⟩, ⟨.polynomial 47, [23, 59, 58], ⟨145, true, (338367/1000000)⟩⟩, ⟨.polynomial 67, [59, 23, 43], ⟨158, true, (101893/200000)⟩⟩, ⟨.polynomial 7, [68, 9, 67, 66, 15], ⟨269, true, (12601/62500)⟩⟩, ⟨.polynomial 107, [76, 52, 9, 70, 43], ⟨38, true, (124139/1000000)⟩⟩, ⟨.polynomial 68, [57, 35, 36, 52, 5], ⟨34, false, (709047/1000000)⟩⟩, ⟨.polynomial 97, [11, 67, 37, 49, 35], ⟨36, true, (183071/1000000)⟩⟩, ⟨.polynomial 69, [38, 55, 2, 7, 59], ⟨138, true, (160743/1000000)⟩⟩]
def state70 : List Endpoint := [⟨138, true, (160743/1000000)⟩, ⟨36, true, (183071/1000000)⟩, ⟨34, false, (709047/1000000)⟩, ⟨38, true, (124139/1000000)⟩, ⟨269, true, (12601/62500)⟩, ⟨158, true, (101893/200000)⟩, ⟨145, true, (338367/1000000)⟩, ⟨137, true, (5114/15625)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 49, [55, 0, 70, 8, 38], ⟨358, true, (138481/1000000)⟩⟩, ⟨.polynomial 98, [10, 68, 71, 7, 37], ⟨148, true, (150173/500000)⟩⟩, ⟨.polynomial 50, [15, 8, 13, 57, 39], ⟨45, true, (8177/25000)⟩⟩, ⟨.polynomial 99, [49, 9, 13, 58, 40], ⟨245, true, (20757/100000)⟩⟩, ⟨.polynomial 90, [12, 71, 3, 10, 61], ⟨345, true, (140893/1000000)⟩⟩, ⟨.polynomial 90, [41, 62, 13, 72, 11], ⟨358, false, (104029/250000)⟩⟩, ⟨.polynomial 53, [45, 71, 17, 13, 43], ⟨17, true, (174781/1000000)⟩⟩, ⟨.polynomial 72, [39, 29, 80, 76, 42], ⟨236, false, (310221/1000000)⟩⟩]
def state71 : List Endpoint := [⟨236, false, (310221/1000000)⟩, ⟨17, true, (174781/1000000)⟩, ⟨358, false, (104029/250000)⟩, ⟨345, true, (140893/1000000)⟩, ⟨245, true, (20757/100000)⟩, ⟨45, true, (8177/25000)⟩, ⟨148, true, (150173/500000)⟩, ⟨358, true, (138481/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 73, [61, 76, 79, 77, 34], ⟨236, true, (151889/1000000)⟩⟩, ⟨.polynomial 102, [82, 43, 80, 44, 41], ⟨567, true, (142681/1000000)⟩⟩, ⟨.polynomial 75, [55, 75, 51, 17, 29], ⟨127, true, (307971/1000000)⟩⟩, ⟨.polynomial 13, [54, 76, 52, 77, 42], ⟨457, true, (155623/1000000)⟩⟩, ⟨.polynomial 19, [7, 65, 18, 3, 21, 85, 49], ⟨246, true, (38081/250000)⟩⟩, ⟨.polynomial 20, [21, 84, 78, 4, 20, 86, 45], ⟨357, true, (163617/500000)⟩⟩, ⟨.polynomial 20, [22, 85, 79, 5, 21, 87, 33], ⟨126, true, (12837/50000)⟩⟩, ⟨.polynomial 108, [20, 6, 15, 88, 14, 0, 52], ⟨268, true, (148183/1000000)⟩⟩]
def state72 : List Endpoint := [⟨268, true, (148183/1000000)⟩, ⟨126, true, (12837/50000)⟩, ⟨357, true, (163617/500000)⟩, ⟨246, true, (38081/250000)⟩, ⟨457, true, (155623/1000000)⟩, ⟨127, true, (307971/1000000)⟩, ⟨567, true, (142681/1000000)⟩, ⟨236, true, (151889/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 109, [81, 0, 65, 89, 21, 87, 48], ⟨578, true, (1813/8000)⟩⟩, ⟨.polynomial 56, [14, 86, 34, 56, 95, 25, 55], ⟨56, true, (125793/500000)⟩⟩, ⟨.polynomial 22, [28, 86, 83, 9, 59, 87, 49], ⟨356, true, (269253/1000000)⟩⟩, ⟨.polynomial 100, [65, 17, 18, 63, 93, 25, 57], ⟨258, true, (56053/200000)⟩⟩, ⟨.polynomial 77, [28, 98, 31, 60, 59, 37, 80], ⟨146, true, (56419/250000)⟩⟩, ⟨.polynomial 106, [92, 85, 83, 31, 25, 86, 63], ⟨279, true, (38781/200000)⟩⟩, ⟨.polynomial 58, [89, 29, 21, 88, 92, 87, 58], ⟨178, true, (204287/1000000)⟩⟩, ⟨.polynomial 60, [24, 5, 4], ⟨35, true, (70391/100000)⟩⟩]
def state73 : List Endpoint := [⟨35, true, (70391/100000)⟩, ⟨178, true, (204287/1000000)⟩, ⟨279, true, (38781/200000)⟩, ⟨146, true, (56419/250000)⟩, ⟨258, true, (56053/200000)⟩, ⟨356, true, (269253/1000000)⟩, ⟨56, true, (125793/500000)⟩, ⟨578, true, (1813/8000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨35, true, (70391/100000)⟩, ⟨178, true, (204287/1000000)⟩, ⟨279, true, (38781/200000)⟩, ⟨146, true, (56419/250000)⟩, ⟨258, true, (56053/200000)⟩, ⟨356, true, (269253/1000000)⟩, ⟨56, true, (125793/500000)⟩, ⟨578, true, (1813/8000)⟩, ⟨126, true, (12837/50000)⟩, ⟨357, true, (163617/500000)⟩, ⟨246, true, (38081/250000)⟩, ⟨457, true, (155623/1000000)⟩, ⟨127, true, (307971/1000000)⟩, ⟨567, true, (142681/1000000)⟩, ⟨236, true, (151889/1000000)⟩, ⟨236, false, (310221/1000000)⟩, ⟨17, true, (174781/1000000)⟩, ⟨358, false, (104029/250000)⟩, ⟨345, true, (140893/1000000)⟩, ⟨245, true, (20757/100000)⟩, ⟨358, true, (138481/1000000)⟩, ⟨36, true, (183071/1000000)⟩, ⟨34, false, (709047/1000000)⟩, ⟨137, true, (5114/15625)⟩, ⟨48, true, (178739/500000)⟩, ⟨247, false, (340639/500000)⟩, ⟨136, false, (43581/250000)⟩, ⟨257, false, (407123/1000000)⟩, ⟨456, false, (86003/250000)⟩, ⟨356, false, (375247/1000000)⟩, ⟨156, true, (394771/1000000)⟩, ⟨345, false, (127189/500000)⟩, ⟨346, true, (171099/1000000)⟩, ⟨237, true, (331361/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 31, 36, 40, 42, 44, 45, 46, 59, 60, 64, 69, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 27, [54, 16, 42], ⟨15, true, (360781/1000000)⟩⟩, ⟨.polynomial 79, [16, 51, 30], ⟨235, false, (148117/250000)⟩⟩, ⟨.polynomial 101, [35, 29, 11], ⟨235, true, (15717/62500)⟩⟩, ⟨.polynomial 110, [17, 11, 29], ⟨123, true, (46861/200000)⟩⟩, ⟨.polynomial 80, [18, 52, 49], ⟨237, true, (337889/1000000)⟩⟩, ⟨.polynomial 92, [15, 13, 8], ⟨124, true, (31737/50000)⟩⟩, ⟨.polynomial 93, [41, 56, 14], ⟨156, false, (487441/1000000)⟩⟩, ⟨.polynomial 29, [57, 55, 20], ⟨257, true, (328681/1000000)⟩⟩]
def state74 : List Endpoint := [⟨257, true, (328681/1000000)⟩, ⟨156, false, (487441/1000000)⟩, ⟨124, true, (31737/50000)⟩, ⟨237, true, (337889/1000000)⟩, ⟨123, true, (46861/200000)⟩, ⟨235, true, (15717/62500)⟩, ⟨235, false, (148117/250000)⟩, ⟨15, true, (360781/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 94, [40, 54, 11], ⟨134, true, (19591/40000)⟩⟩, ⟨.polynomial 82, [14, 55, 39], ⟨135, true, (23657/31250)⟩⟩, ⟨.polynomial 33, [21, 53, 52], ⟨145, true, (341623/1000000)⟩⟩, ⟨.polynomial 62, [53, 18, 12], ⟨158, true, (65489/125000)⟩⟩, ⟨.polynomial 111, [43, 10], ⟨245, false, (151109/250000)⟩⟩, ⟨.polynomial 64, [8, 38], ⟨234, true, (28217/250000)⟩⟩, ⟨.polynomial 84, [19, 42], ⟨346, true, (178709/1000000)⟩⟩, ⟨.polynomial 37, [14], ⟨13, true, (360781/1000000)⟩⟩]
def state75 : List Endpoint := [⟨13, true, (360781/1000000)⟩, ⟨346, true, (178709/1000000)⟩, ⟨234, true, (28217/250000)⟩, ⟨245, false, (151109/250000)⟩, ⟨158, true, (65489/125000)⟩, ⟨145, true, (341623/1000000)⟩, ⟨135, true, (23657/31250)⟩, ⟨134, true, (19591/40000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 38, [5], ⟨134, false, (658377/1000000)⟩⟩, ⟨.polynomial 38, [8], ⟨145, false, (20409/40000)⟩⟩, ⟨.polynomial 39, [36], ⟨135, false, (859107/1000000)⟩⟩, ⟨.polynomial 39, [9], ⟨345, false, (7593/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [42, 5, 75, 41, 19, 10, 9], ⟨156, true, (50117/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [43, 6, 76, 42, 37, 44, 64], ⟨167, true, (72171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 27, 28, 43, 46, 69, 66], ⟨468, true, (34849/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [58, 2, 31, 73, 58], ⟨126, false, (68649/200000)⟩⟩]
def state76 : List Endpoint := [⟨126, false, (68649/200000)⟩, ⟨468, true, (34849/200000)⟩, ⟨167, true, (72171/500000)⟩, ⟨156, true, (50117/125000)⟩, ⟨345, false, (7593/31250)⟩, ⟨135, false, (859107/1000000)⟩, ⟨145, false, (20409/40000)⟩, ⟨134, false, (658377/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [59, 66, 36, 16, 59], ⟨127, false, (831/2000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [60, 67, 37, 17, 21, 6], ⟨137, false, (200177/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [61, 68, 38, 18, 45, 15], ⟨457, true, (157181/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [62, 69, 39, 19, 31, 15], ⟨578, true, (29603/125000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 0,5, false⟩, [55, 41, 76, 78, 66, 82], ⟨56, false, (4419/12500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 1,7, false⟩, [56, 42, 77, 79, 4, 71], ⟨167, false, (204429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 9, 76, 35, 30, 14], ⟨36, true, (23659/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [12, 10, 77, 36, 12], ⟨356, false, (365171/1000000)⟩⟩]
def state77 : List Endpoint := [⟨356, false, (365171/1000000)⟩, ⟨36, true, (23659/125000)⟩, ⟨167, false, (204429/1000000)⟩, ⟨56, false, (4419/12500)⟩, ⟨578, true, (29603/125000)⟩, ⟨457, true, (157181/1000000)⟩, ⟨137, false, (200177/500000)⟩, ⟨127, false, (831/2000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 11, 78, 37, 12, 14], ⟨456, false, (33027/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [14, 75, 56, 42, 17, 32], ⟨17, true, (88251/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,4, true⟩, [15, 76, 57, 43, 20, 21, 70], ⟨247, false, (166437/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [16, 77, 58, 44, 32, 70], ⟨257, false, (40039/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [17, 78, 59, 45, 17], ⟨357, false, (438811/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,1, false⟩, [11, 15, 82, 83, 11], ⟨136, false, (40753/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [12, 16, 83, 84, 56, 27, 11], ⟨456, true, (38261/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 17, 84, 85, 22, 82], ⟨146, false, (3309/10000)⟩⟩]
def state78 : List Endpoint := [⟨146, false, (3309/10000)⟩, ⟨456, true, (38261/200000)⟩, ⟨136, false, (40753/250000)⟩, ⟨357, false, (438811/1000000)⟩, ⟨257, false, (40039/100000)⟩, ⟨247, false, (166437/250000)⟩, ⟨17, true, (88251/500000)⟩, ⟨456, false, (33027/100000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨146, false, (3309/10000)⟩, ⟨456, true, (38261/200000)⟩, ⟨136, false, (40753/250000)⟩, ⟨357, false, (438811/1000000)⟩, ⟨257, false, (40039/100000)⟩, ⟨247, false, (166437/250000)⟩, ⟨17, true, (88251/500000)⟩, ⟨456, false, (33027/100000)⟩, ⟨356, false, (365171/1000000)⟩, ⟨36, true, (23659/125000)⟩, ⟨167, false, (204429/1000000)⟩, ⟨56, false, (4419/12500)⟩, ⟨578, true, (29603/125000)⟩, ⟨457, true, (157181/1000000)⟩, ⟨127, false, (831/2000)⟩, ⟨126, false, (68649/200000)⟩, ⟨468, true, (34849/200000)⟩, ⟨167, true, (72171/500000)⟩, ⟨156, true, (50117/125000)⟩, ⟨345, false, (7593/31250)⟩, ⟨135, false, (859107/1000000)⟩, ⟨134, false, (658377/1000000)⟩, ⟨13, true, (360781/1000000)⟩, ⟨346, true, (178709/1000000)⟩, ⟨257, true, (328681/1000000)⟩, ⟨156, false, (487441/1000000)⟩, ⟨124, true, (31737/50000)⟩, ⟨237, true, (337889/1000000)⟩, ⟨123, true, (46861/200000)⟩, ⟨235, true, (15717/62500)⟩, ⟨235, false, (148117/250000)⟩, ⟨178, true, (204287/1000000)⟩, ⟨279, true, (38781/200000)⟩, ⟨146, true, (56419/250000)⟩, ⟨356, true, (269253/1000000)⟩, ⟨56, true, (125793/500000)⟩, ⟨126, true, (12837/50000)⟩, ⟨358, false, (104029/250000)⟩, ⟨345, true, (140893/1000000)⟩, ⟨358, true, (138481/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 45, 46, 48, 57, 58, 60, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 66, [9, 35, 34], ⟨35, true, (710111/1000000)⟩⟩, ⟨.polynomial 42, [61, 58, 17], ⟨48, true, (72049/200000)⟩⟩, ⟨.polynomial 43, [61, 8, 49], ⟨15, true, (181251/500000)⟩⟩, ⟨.polynomial 95, [58, 39, 21], ⟨125, true, (187669/250000)⟩⟩, ⟨.polynomial 96, [27, 55, 37], ⟨134, true, (99477/200000)⟩⟩, ⟨.polynomial 88, [39, 56, 23], ⟨135, true, (763189/1000000)⟩⟩, ⟨.polynomial 46, [57, 56, 23], ⟨137, true, (165171/500000)⟩⟩, ⟨.polynomial 47, [20, 55, 54], ⟨145, true, (343181/1000000)⟩⟩]
def state79 : List Endpoint := [⟨145, true, (343181/1000000)⟩, ⟨137, true, (165171/500000)⟩, ⟨135, true, (763189/1000000)⟩, ⟨134, true, (99477/200000)⟩, ⟨125, true, (187669/250000)⟩, ⟨15, true, (181251/500000)⟩, ⟨48, true, (72049/200000)⟩, ⟨35, true, (710111/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 67, [55, 20, 39], ⟨158, true, (534111/1000000)⟩⟩, ⟨.polynomial 7, [64, 41, 63, 62, 13], ⟨269, true, (51559/250000)⟩⟩, ⟨.polynomial 68, [52, 31, 32, 48, 4], ⟨34, false, (344759/500000)⟩⟩, ⟨.polynomial 97, [10, 62, 33, 45, 31], ⟨36, true, (189943/1000000)⟩⟩, ⟨.polynomial 8, [40, 51, 68, 6, 42], ⟨138, true, (174563/1000000)⟩⟩, ⟨.polynomial 49, [51, 0, 65, 7, 34], ⟨358, true, (145161/1000000)⟩⟩, ⟨.polynomial 49, [35, 51, 52, 1, 8], ⟨348, false, (326743/1000000)⟩⟩, ⟨.polynomial 98, [10, 64, 67, 7, 34], ⟨148, true, (321729/1000000)⟩⟩]
def state80 : List Endpoint := [⟨148, true, (321729/1000000)⟩, ⟨348, false, (326743/1000000)⟩, ⟨358, true, (145161/1000000)⟩, ⟨138, true, (174563/1000000)⟩, ⟨36, true, (189943/1000000)⟩, ⟨34, false, (344759/500000)⟩, ⟨269, true, (51559/250000)⟩, ⟨158, true, (534111/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 50, [15, 8, 13, 54, 36], ⟨45, true, (42889/125000)⟩⟩, ⟨.polynomial 99, [46, 9, 13, 55, 37], ⟨245, true, (55891/250000)⟩⟩, ⟨.polynomial 90, [12, 67, 4, 10, 58], ⟨345, true, (456/3125)⟩⟩, ⟨.polynomial 90, [38, 59, 13, 68, 11], ⟨358, false, (189637/500000)⟩⟩, ⟨.polynomial 53, [42, 67, 17, 13, 40], ⟨17, true, (178443/1000000)⟩⟩, ⟨.polynomial 112, [32, 21, 81, 39, 22], ⟨16, false, (16663/40000)⟩⟩, ⟨.polynomial 72, [37, 30, 77, 73, 40], ⟨236, false, (58211/200000)⟩⟩, ⟨.polynomial 73, [59, 73, 76, 74, 33], ⟨236, true, (31821/200000)⟩⟩]
def state81 : List Endpoint := [⟨236, true, (31821/200000)⟩, ⟨236, false, (58211/200000)⟩, ⟨16, false, (16663/40000)⟩, ⟨17, true, (178443/1000000)⟩, ⟨358, false, (189637/500000)⟩, ⟨345, true, (456/3125)⟩, ⟨245, true, (55891/250000)⟩, ⟨45, true, (42889/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 102, [79, 41, 77, 42, 39], ⟨567, true, (147739/1000000)⟩⟩, ⟨.polynomial 75, [52, 72, 49, 18, 28], ⟨127, true, (63809/200000)⟩⟩, ⟨.polynomial 19, [7, 62, 18, 2, 21, 81, 46], ⟨246, true, (80503/500000)⟩⟩, ⟨.polynomial 20, [21, 80, 74, 3, 20, 82, 42], ⟨357, true, (339393/1000000)⟩⟩, ⟨.polynomial 20, [22, 81, 75, 4, 21, 83, 31], ⟨126, true, (265479/1000000)⟩⟩, ⟨.polynomial 108, [20, 5, 16, 84, 15, 0, 49], ⟨268, true, (16267/100000)⟩⟩, ⟨.polynomial 113, [22, 83, 77, 3, 78, 85, 45], ⟨457, true, (161803/1000000)⟩⟩, ⟨.polynomial 109, [78, 1, 62, 86, 22, 84, 46], ⟨578, true, (122069/500000)⟩⟩]
def state82 : List Endpoint := [⟨578, true, (122069/500000)⟩, ⟨457, true, (161803/1000000)⟩, ⟨268, true, (16267/100000)⟩, ⟨126, true, (265479/1000000)⟩, ⟨357, true, (339393/1000000)⟩, ⟨246, true, (80503/500000)⟩, ⟨127, true, (63809/200000)⟩, ⟨567, true, (147739/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 56, [15, 83, 33, 54, 92, 26, 53], ⟨56, true, (16319/62500)⟩⟩, ⟨.polynomial 57, [0, 26, 8, 55, 92, 84, 53], ⟨67, true, (172509/1000000)⟩⟩, ⟨.polynomial 22, [30, 84, 81, 10, 58, 85, 48], ⟨356, true, (693/2500)⟩⟩, ⟨.polynomial 100, [64, 19, 21, 61, 91, 27, 56], ⟨258, true, (19457/62500)⟩⟩, ⟨.polynomial 77, [30, 96, 33, 59, 58, 37, 78], ⟨146, true, (233633/1000000)⟩⟩, ⟨.polynomial 106, [90, 83, 81, 33, 27, 84, 62], ⟨279, true, (40063/200000)⟩⟩, ⟨.polynomial 58, [87, 31, 24, 86, 90, 85, 57], ⟨178, true, (54399/250000)⟩⟩, ⟨.polynomial 60, [27, 6, 4], ⟨35, true, (728247/1000000)⟩⟩]
def state83 : List Endpoint := [⟨35, true, (728247/1000000)⟩, ⟨178, true, (54399/250000)⟩, ⟨279, true, (40063/200000)⟩, ⟨146, true, (233633/1000000)⟩, ⟨258, true, (19457/62500)⟩, ⟨356, true, (693/2500)⟩, ⟨67, true, (172509/1000000)⟩, ⟨56, true, (16319/62500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨35, true, (728247/1000000)⟩, ⟨178, true, (54399/250000)⟩, ⟨279, true, (40063/200000)⟩, ⟨146, true, (233633/1000000)⟩, ⟨258, true, (19457/62500)⟩, ⟨356, true, (693/2500)⟩, ⟨67, true, (172509/1000000)⟩, ⟨56, true, (16319/62500)⟩, ⟨578, true, (122069/500000)⟩, ⟨457, true, (161803/1000000)⟩, ⟨126, true, (265479/1000000)⟩, ⟨357, true, (339393/1000000)⟩, ⟨246, true, (80503/500000)⟩, ⟨127, true, (63809/200000)⟩, ⟨567, true, (147739/1000000)⟩, ⟨236, true, (31821/200000)⟩, ⟨236, false, (58211/200000)⟩, ⟨16, false, (16663/40000)⟩, ⟨17, true, (178443/1000000)⟩, ⟨358, false, (189637/500000)⟩, ⟨345, true, (456/3125)⟩, ⟨245, true, (55891/250000)⟩, ⟨148, true, (321729/1000000)⟩, ⟨348, false, (326743/1000000)⟩, ⟨358, true, (145161/1000000)⟩, ⟨36, true, (189943/1000000)⟩, ⟨34, false, (344759/500000)⟩, ⟨137, true, (165171/500000)⟩, ⟨48, true, (72049/200000)⟩, ⟨136, false, (40753/250000)⟩, ⟨257, false, (40039/100000)⟩, ⟨247, false, (166437/250000)⟩, ⟨456, false, (33027/100000)⟩, ⟨356, false, (365171/1000000)⟩, ⟨156, true, (50117/125000)⟩, ⟨134, false, (658377/1000000)⟩, ⟨346, true, (178709/1000000)⟩, ⟨156, false, (487441/1000000)⟩, ⟨237, true, (337889/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 33, 38, 42, 44, 45, 47, 48, 58, 61, 63, 65, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 114, [7, 17, 37], ⟨15, false, (20091/31250)⟩⟩, ⟨.polynomial 27, [59, 19, 47], ⟨15, true, (364443/1000000)⟩⟩, ⟨.polynomial 79, [18, 56, 35], ⟨235, false, (281613/500000)⟩⟩, ⟨.polynomial 101, [41, 33, 14], ⟨235, true, (69223/250000)⟩⟩, ⟨.polynomial 110, [19, 14, 33], ⟨123, true, (65393/250000)⟩⟩, ⟨.polynomial 80, [20, 57, 54], ⟨237, true, (69021/200000)⟩⟩, ⟨.polynomial 92, [18, 16, 9], ⟨124, true, (330059/500000)⟩⟩, ⟨.polynomial 93, [47, 61, 17], ⟨156, false, (239351/500000)⟩⟩]
def state84 : List Endpoint := [⟨156, false, (239351/500000)⟩, ⟨124, true, (330059/500000)⟩, ⟨237, true, (69021/200000)⟩, ⟨123, true, (65393/250000)⟩, ⟨235, true, (69223/250000)⟩, ⟨235, false, (281613/500000)⟩, ⟨15, true, (364443/1000000)⟩, ⟨15, false, (20091/31250)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 29, [62, 60, 22], ⟨257, true, (333739/1000000)⟩⟩, ⟨.polynomial 94, [45, 59, 12], ⟨134, true, (252671/500000)⟩⟩, ⟨.polynomial 115, [45, 33, 32], ⟨138, false, (663391/1000000)⟩⟩, ⟨.polynomial 82, [16, 61, 45], ⟨135, true, (12049/15625)⟩⟩, ⟨.polynomial 33, [21, 59, 58], ⟨145, true, (347803/1000000)⟩⟩, ⟨.polynomial 62, [59, 21, 14], ⟨158, true, (277367/500000)⟩⟩, ⟨.polynomial 64, [8, 45], ⟨234, true, (120517/1000000)⟩⟩, ⟨.polynomial 84, [20, 47], ⟨346, true, (187707/1000000)⟩⟩]
def state85 : List Endpoint := [⟨346, true, (187707/1000000)⟩, ⟨234, true, (120517/1000000)⟩, ⟨158, true, (277367/500000)⟩, ⟨145, true, (347803/1000000)⟩, ⟨135, true, (12049/15625)⟩, ⟨138, false, (663391/1000000)⟩, ⟨134, true, (252671/500000)⟩, ⟨257, true, (333739/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 37, [14], ⟨13, true, (364443/1000000)⟩⟩, ⟨.polynomial 38, [4], ⟨134, false, (652197/1000000)⟩⟩, ⟨.polynomial 38, [8], ⟨145, false, (247329/500000)⟩⟩, ⟨.polynomial 39, [39], ⟨135, false, (2669/3125)⟩⟩, ⟨.polynomial 39, [8], ⟨345, false, (3576/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [47, 5, 80, 46, 19, 9, 8], ⟨156, true, (40943/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [48, 6, 81, 47, 40, 49, 69], ⟨167, true, (9267/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 28, 30, 48, 51, 74, 71], ⟨468, true, (88759/500000)⟩⟩]
def state86 : List Endpoint := [⟨468, true, (88759/500000)⟩, ⟨167, true, (9267/62500)⟩, ⟨156, true, (40943/100000)⟩, ⟨345, false, (3576/15625)⟩, ⟨135, false, (2669/3125)⟩, ⟨145, false, (247329/500000)⟩, ⟨134, false, (652197/1000000)⟩, ⟨13, true, (364443/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [64, 2, 34, 78, 64], ⟨126, false, (334751/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [65, 71, 38, 16, 65], ⟨127, false, (205221/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 72, 39, 17, 11, 46, 16], ⟨347, true, (283607/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [67, 73, 40, 18, 22, 7], ⟨137, false, (38967/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [68, 74, 41, 19, 49, 15], ⟨457, true, (32697/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,8, true⟩, [69, 75, 42, 20, 33, 15], ⟨578, true, (10229/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 8, 80, 35, 30, 13], ⟨36, true, (197581/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [11, 9, 81, 36, 11], ⟨356, false, (7033/20000)⟩⟩]
def state87 : List Endpoint := [⟨356, false, (7033/20000)⟩, ⟨36, true, (197581/1000000)⟩, ⟨578, true, (10229/40000)⟩, ⟨457, true, (32697/200000)⟩, ⟨137, false, (38967/100000)⟩, ⟨347, true, (283607/1000000)⟩, ⟨127, false, (205221/500000)⟩, ⟨126, false, (334751/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 10, 82, 37, 11, 13], ⟨456, false, (313379/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 79, 60, 44, 16, 31], ⟨17, true, (180643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,5, true⟩, [14, 80, 61, 45, 30, 74], ⟨257, false, (78413/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [15, 81, 62, 46, 15], ⟨357, false, (215369/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [16, 82, 63, 47, 55, 25], ⟨378, false, (30079/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 14, 86, 87, 27, 10], ⟨346, true, (188293/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,1, false⟩, [10, 15, 87, 88, 10], ⟨136, false, (74199/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [11, 16, 88, 89, 59, 26, 10], ⟨456, true, (99147/500000)⟩⟩]
def state88 : List Endpoint := [⟨456, true, (99147/500000)⟩, ⟨136, false, (74199/500000)⟩, ⟨346, true, (188293/1000000)⟩, ⟨378, false, (30079/62500)⟩, ⟨357, false, (215369/500000)⟩, ⟨257, false, (78413/200000)⟩, ⟨17, true, (180643/1000000)⟩, ⟨456, false, (313379/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨456, true, (99147/500000)⟩, ⟨136, false, (74199/500000)⟩, ⟨346, true, (188293/1000000)⟩, ⟨378, false, (30079/62500)⟩, ⟨357, false, (215369/500000)⟩, ⟨257, false, (78413/200000)⟩, ⟨17, true, (180643/1000000)⟩, ⟨456, false, (313379/1000000)⟩, ⟨356, false, (7033/20000)⟩, ⟨36, true, (197581/1000000)⟩, ⟨578, true, (10229/40000)⟩, ⟨457, true, (32697/200000)⟩, ⟨137, false, (38967/100000)⟩, ⟨347, true, (283607/1000000)⟩, ⟨127, false, (205221/500000)⟩, ⟨126, false, (334751/1000000)⟩, ⟨468, true, (88759/500000)⟩, ⟨167, true, (9267/62500)⟩, ⟨156, true, (40943/100000)⟩, ⟨345, false, (3576/15625)⟩, ⟨135, false, (2669/3125)⟩, ⟨134, false, (652197/1000000)⟩, ⟨13, true, (364443/1000000)⟩, ⟨257, true, (333739/1000000)⟩, ⟨156, false, (239351/500000)⟩, ⟨124, true, (330059/500000)⟩, ⟨237, true, (69021/200000)⟩, ⟨123, true, (65393/250000)⟩, ⟨235, true, (69223/250000)⟩, ⟨235, false, (281613/500000)⟩, ⟨15, false, (20091/31250)⟩, ⟨178, true, (54399/250000)⟩, ⟨279, true, (40063/200000)⟩, ⟨146, true, (233633/1000000)⟩, ⟨356, true, (693/2500)⟩, ⟨67, true, (172509/1000000)⟩, ⟨56, true, (16319/62500)⟩, ⟨126, true, (265479/1000000)⟩, ⟨345, true, (456/3125)⟩, ⟨148, true, (321729/1000000)⟩, ⟨358, true, (145161/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 45, 46, 47, 50, 60, 62, 64, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 17, 51, 52, 21, 49], ⟨146, false, (318691/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,7, true⟩, [13, 18, 52, 53, 5, 49], ⟨567, false, (10147/50000)⟩⟩, ⟨.polynomial 66, [11, 38, 36], ⟨35, true, (147177/200000)⟩⟩, ⟨.polynomial 42, [64, 61, 19], ⟨48, true, (181759/500000)⟩⟩, ⟨.polynomial 43, [64, 10, 52], ⟨15, true, (366643/1000000)⟩⟩, ⟨.polynomial 95, [61, 42, 23], ⟨125, true, (767909/1000000)⟩⟩, ⟨.polynomial 96, [8, 58, 39], ⟨134, true, (257463/500000)⟩⟩, ⟨.polynomial 88, [41, 59, 25], ⟨135, true, (77963/100000)⟩⟩]
def state89 : List Endpoint := [⟨135, true, (77963/100000)⟩, ⟨134, true, (257463/500000)⟩, ⟨125, true, (767909/1000000)⟩, ⟨15, true, (366643/1000000)⟩, ⟨48, true, (181759/500000)⟩, ⟨35, true, (147177/200000)⟩, ⟨567, false, (10147/50000)⟩, ⟨146, false, (318691/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 46, [60, 59, 25], ⟨137, true, (5223/15625)⟩⟩, ⟨.polynomial 47, [20, 58, 57], ⟨145, true, (69897/200000)⟩⟩, ⟨.polynomial 67, [58, 20, 41], ⟨158, true, (566321/1000000)⟩⟩, ⟨.polynomial 7, [67, 43, 66, 65, 16], ⟨269, true, (26517/125000)⟩⟩, ⟨.polynomial 68, [55, 33, 34, 50, 4], ⟨34, false, (332509/500000)⟩⟩, ⟨.polynomial 97, [10, 65, 35, 47, 33], ⟨36, true, (198413/1000000)⟩⟩, ⟨.polynomial 116, [40, 67, 71, 27, 17], ⟨234, true, (121493/1000000)⟩⟩, ⟨.polynomial 8, [42, 55, 72, 7, 44], ⟨138, true, (196147/1000000)⟩⟩]
def state90 : List Endpoint := [⟨138, true, (196147/1000000)⟩, ⟨234, true, (121493/1000000)⟩, ⟨36, true, (198413/1000000)⟩, ⟨34, false, (332509/500000)⟩, ⟨269, true, (26517/125000)⟩, ⟨158, true, (566321/1000000)⟩, ⟨145, true, (69897/200000)⟩, ⟨137, true, (5223/15625)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 49, [54, 0, 69, 8, 37], ⟨358, true, (9691/62500)⟩⟩, ⟨.polynomial 117, [10, 68, 30, 69, 29], ⟨346, true, (9529/50000)⟩⟩, ⟨.polynomial 118, [3, 57, 43, 71, 39], ⟨248, true, (77031/500000)⟩⟩, ⟨.polynomial 98, [12, 69, 72, 9, 38], ⟨148, true, (351257/1000000)⟩⟩, ⟨.polynomial 50, [17, 10, 15, 58, 40], ⟨45, true, (363761/1000000)⟩⟩, ⟨.polynomial 99, [49, 11, 15, 59, 41], ⟨245, true, (489/2000)⟩⟩, ⟨.polynomial 90, [14, 72, 5, 12, 63], ⟨345, true, (3061/20000)⟩⟩, ⟨.polynomial 119, [85, 70, 82, 17, 53], ⟨129, true, (62267/500000)⟩⟩]
def state91 : List Endpoint := [⟨129, true, (62267/500000)⟩, ⟨345, true, (3061/20000)⟩, ⟨245, true, (489/2000)⟩, ⟨45, true, (363761/1000000)⟩, ⟨148, true, (351257/1000000)⟩, ⟨248, true, (77031/500000)⟩, ⟨346, true, (9529/50000)⟩, ⟨358, true, (9691/62500)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 120, [46, 14, 19, 17, 44], ⟨14, true, (370177/1000000)⟩⟩, ⟨.polynomial 121, [47, 43, 20, 77, 45], ⟨16, true, (21463/100000)⟩⟩, ⟨.polynomial 53, [48, 74, 21, 17, 46], ⟨17, true, (183181/1000000)⟩⟩, ⟨.polynomial 122, [52, 73, 3, 76, 41], ⟨149, true, (17779/100000)⟩⟩, ⟨.polynomial 123, [64, 82, 63, 84, 26], ⟨26, true, (198709/1000000)⟩⟩, ⟨.polynomial 124, [85, 80, 83, 63, 27], ⟨236, true, (169649/1000000)⟩⟩, ⟨.polynomial 102, [86, 47, 84, 48, 45], ⟨567, true, (154939/1000000)⟩⟩, ⟨.polynomial 125, [83, 0, 82, 49, 39], ⟨167, true, (149257/1000000)⟩⟩]
def state92 : List Endpoint := [⟨167, true, (149257/1000000)⟩, ⟨567, true, (154939/1000000)⟩, ⟨236, true, (169649/1000000)⟩, ⟨26, true, (198709/1000000)⟩, ⟨149, true, (17779/100000)⟩, ⟨17, true, (183181/1000000)⟩, ⟨16, true, (21463/100000)⟩, ⟨14, true, (370177/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨167, true, (149257/1000000)⟩, ⟨567, true, (154939/1000000)⟩, ⟨236, true, (169649/1000000)⟩, ⟨26, true, (198709/1000000)⟩, ⟨149, true, (17779/100000)⟩, ⟨17, true, (183181/1000000)⟩, ⟨16, true, (21463/100000)⟩, ⟨14, true, (370177/1000000)⟩, ⟨345, true, (3061/20000)⟩, ⟨245, true, (489/2000)⟩, ⟨45, true, (363761/1000000)⟩, ⟨148, true, (351257/1000000)⟩, ⟨248, true, (77031/500000)⟩, ⟨346, true, (9529/50000)⟩, ⟨358, true, (9691/62500)⟩, ⟨138, true, (196147/1000000)⟩, ⟨36, true, (198413/1000000)⟩, ⟨34, false, (332509/500000)⟩, ⟨269, true, (26517/125000)⟩, ⟨158, true, (566321/1000000)⟩, ⟨145, true, (69897/200000)⟩, ⟨137, true, (5223/15625)⟩, ⟨135, true, (77963/100000)⟩, ⟨134, true, (257463/500000)⟩, ⟨125, true, (767909/1000000)⟩, ⟨15, true, (366643/1000000)⟩, ⟨48, true, (181759/500000)⟩, ⟨146, false, (318691/1000000)⟩, ⟨456, true, (99147/500000)⟩, ⟨136, false, (74199/500000)⟩, ⟨357, false, (215369/500000)⟩, ⟨257, false, (78413/200000)⟩, ⟨456, false, (313379/1000000)⟩, ⟨356, false, (7033/20000)⟩, ⟨127, false, (205221/500000)⟩, ⟨126, false, (334751/1000000)⟩, ⟨156, true, (40943/100000)⟩, ⟨135, false, (2669/3125)⟩, ⟨134, false, (652197/1000000)⟩, ⟨13, true, (364443/1000000)⟩, ⟨257, true, (333739/1000000)⟩, ⟨156, false, (239351/500000)⟩, ⟨237, true, (69021/200000)⟩, ⟨279, true, (40063/200000)⟩, ⟨126, true, (265479/1000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 36, 37, 39, 40, 46, 47, 50, 52, 53, 54, 55, 56, 58, 64, 69, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 126, [40, 49, 43, 51, 34], ⟨579, true, (7563/62500)⟩⟩, ⟨.polynomial 127, [28, 48, 8, 60, 63, 25, 7], ⟨245, false, (265701/500000)⟩⟩, ⟨.polynomial 19, [10, 46, 22, 4, 25, 61, 39], ⟨246, true, (86531/500000)⟩⟩, ⟨.polynomial 20, [25, 60, 54, 5, 24, 62, 38], ⟨357, true, (178297/500000)⟩⟩, ⟨.polynomial 20, [26, 61, 55, 6, 25, 63, 34], ⟨126, true, (277129/1000000)⟩⟩, ⟨.polynomial 108, [24, 7, 20, 64, 19, 0, 42], ⟨268, true, (1151/6250)⟩⟩, ⟨.polynomial 113, [26, 63, 57, 3, 58, 65, 41], ⟨457, true, (17101/100000)⟩⟩, ⟨.polynomial 56, [17, 62, 35, 46, 69, 29, 45], ⟨56, true, (273847/1000000)⟩⟩]
def state93 : List Endpoint := [⟨56, true, (273847/1000000)⟩, ⟨457, true, (17101/100000)⟩, ⟨268, true, (1151/6250)⟩, ⟨126, true, (277129/1000000)⟩, ⟨357, true, (178297/500000)⟩, ⟨246, true, (86531/500000)⟩, ⟨245, false, (265701/500000)⟩, ⟨579, true, (7563/62500)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 22, [32, 62, 59, 10, 48, 63, 41], ⟨127, true, (42027/125000)⟩⟩, ⟨.polynomial 22, [33, 63, 60, 11, 49, 64, 43], ⟨356, true, (36007/125000)⟩⟩, ⟨.polynomial 77, [32, 72, 35, 23, 49, 38, 56], ⟨146, true, (244893/1000000)⟩⟩, ⟨.polynomial 106, [68, 61, 59, 35, 29, 62, 52], ⟨279, true, (104233/500000)⟩⟩, ⟨.polynomial 128, [37, 60, 18, 11, 4, 61, 53], ⟨79, true, (89343/500000)⟩⟩, ⟨.polynomial 25, [16, 75, 10], ⟨24, true, (464771/1000000)⟩⟩, ⟨.polynomial 59, [17, 6, 73], ⟨25, true, (141389/250000)⟩⟩, ⟨.polynomial 26, [31, 77, 28], ⟨34, true, (481993/1000000)⟩⟩]
def state94 : List Endpoint := [⟨34, true, (481993/1000000)⟩, ⟨25, true, (141389/250000)⟩, ⟨24, true, (464771/1000000)⟩, ⟨79, true, (89343/500000)⟩, ⟨279, true, (104233/500000)⟩, ⟨146, true, (244893/1000000)⟩, ⟨356, true, (36007/125000)⟩, ⟨127, true, (42027/125000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 60, [32, 8, 6], ⟨35, true, (190079/250000)⟩⟩, ⟨.polynomial 27, [78, 22, 68], ⟨15, true, (369181/1000000)⟩⟩, ⟨.polynomial 129, [79, 5, 17], ⟨59, true, (196347/500000)⟩⟩, ⟨.polynomial 101, [61, 50, 15], ⟨235, true, (154817/500000)⟩⟩, ⟨.polynomial 110, [22, 15, 49], ⟨123, true, (14919/50000)⟩⟩, ⟨.polynomial 80, [23, 78, 75], ⟨237, true, (355649/1000000)⟩⟩, ⟨.polynomial 93, [81, 17, 58], ⟨125, true, (779559/1000000)⟩⟩, ⟨.polynomial 29, [82, 80, 24], ⟨257, true, (340939/1000000)⟩⟩]
def state95 : List Endpoint := [⟨257, true, (340939/1000000)⟩, ⟨125, true, (779559/1000000)⟩, ⟨237, true, (355649/1000000)⟩, ⟨123, true, (14919/50000)⟩, ⟨235, true, (154817/500000)⟩, ⟨59, true, (196347/500000)⟩, ⟨15, true, (369181/1000000)⟩, ⟨35, true, (190079/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨257, true, (340939/1000000)⟩, ⟨125, true, (779559/1000000)⟩, ⟨237, true, (355649/1000000)⟩, ⟨123, true, (14919/50000)⟩, ⟨235, true, (154817/500000)⟩, ⟨59, true, (196347/500000)⟩, ⟨15, true, (369181/1000000)⟩, ⟨35, true, (190079/250000)⟩, ⟨34, true, (481993/1000000)⟩, ⟨25, true, (141389/250000)⟩, ⟨24, true, (464771/1000000)⟩, ⟨279, true, (104233/500000)⟩, ⟨146, true, (244893/1000000)⟩, ⟨356, true, (36007/125000)⟩, ⟨127, true, (42027/125000)⟩, ⟨457, true, (17101/100000)⟩, ⟨268, true, (1151/6250)⟩, ⟨126, true, (277129/1000000)⟩, ⟨357, true, (178297/500000)⟩, ⟨245, false, (265701/500000)⟩, ⟨579, true, (7563/62500)⟩, ⟨167, true, (149257/1000000)⟩, ⟨567, true, (154939/1000000)⟩, ⟨236, true, (169649/1000000)⟩, ⟨149, true, (17779/100000)⟩, ⟨17, true, (183181/1000000)⟩, ⟨345, true, (3061/20000)⟩, ⟨245, true, (489/2000)⟩, ⟨148, true, (351257/1000000)⟩, ⟨248, true, (77031/500000)⟩, ⟨346, true, (9529/50000)⟩, ⟨358, true, (9691/62500)⟩, ⟨36, true, (198413/1000000)⟩, ⟨34, false, (332509/500000)⟩, ⟨48, true, (181759/500000)⟩, ⟨257, false, (78413/200000)⟩, ⟨456, false, (313379/1000000)⟩, ⟨156, true, (40943/100000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 32, 33, 35, 36, 37, 38, 40, 41, 50, 55, 56, 60, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 94, [30, 46, 12], ⟨134, true, (528473/1000000)⟩⟩, ⟨.polynomial 82, [14, 47, 38], ⟨135, true, (395243/500000)⟩⟩, ⟨.polynomial 32, [48, 47, 23], ⟨137, true, (335257/1000000)⟩⟩, ⟨.polynomial 33, [18, 46, 45], ⟨145, true, (35701/100000)⟩⟩, ⟨.polynomial 63, [26, 24, 43], ⟨569, true, (368947/1000000)⟩⟩, ⟨.polynomial 130, [9, 24], ⟨234, true, (148793/1000000)⟩⟩, ⟨.polynomial 84, [19, 42], ⟨346, true, (99907/500000)⟩⟩, ⟨.polynomial 37, [13], ⟨13, true, (369181/1000000)⟩⟩]
def state96 : List Endpoint := [⟨13, true, (369181/1000000)⟩, ⟨346, true, (99907/500000)⟩, ⟨234, true, (148793/1000000)⟩, ⟨569, true, (368947/1000000)⟩, ⟨145, true, (35701/100000)⟩, ⟨137, true, (335257/1000000)⟩, ⟨135, true, (395243/500000)⟩, ⟨134, true, (528473/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 38, [4], ⟨134, false, (64299/100000)⟩⟩, ⟨.polynomial 39, [35], ⟨135, false, (16939/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [43, 3, 62, 42, 16, 8, 6], ⟨156, true, (210643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [44, 4, 63, 43, 36, 8, 54], ⟨167, true, (76987/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 54, 26, 12, 6, 38, 11], ⟨347, true, (152563/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [51, 55, 27, 13, 16, 3], ⟨137, false, (374801/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [52, 56, 28, 14, 41, 10], ⟨457, true, (172551/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [53, 57, 29, 15, 44, 59, 43], ⟨478, true, (204957/1000000)⟩⟩]
def state97 : List Endpoint := [⟨478, true, (204957/1000000)⟩, ⟨457, true, (172551/1000000)⟩, ⟨137, false, (374801/1000000)⟩, ⟨347, true, (152563/500000)⟩, ⟨167, true, (76987/500000)⟩, ⟨156, true, (210643/500000)⟩, ⟨135, false, (16939/20000)⟩, ⟨134, false, (64299/100000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 2,9, true⟩, [51, 38, 64, 66, 65, 27], ⟨269, true, (214069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [7, 6, 63, 30, 9, 23], ⟨16, true, (112087/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,1, true⟩, [8, 60, 15, 36, 21, 19], ⟨127, true, (10667/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [9, 61, 16, 37, 9], ⟨357, false, (418693/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [10, 62, 17, 38, 10], ⟨157, false, (155099/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 9, 66, 67, 68, 49, 5], ⟨468, true, (184861/1000000)⟩⟩]
def state98 : List Endpoint := [⟨468, true, (184861/1000000)⟩, ⟨157, false, (155099/1000000)⟩, ⟨357, false, (418693/1000000)⟩, ⟨127, true, (10667/31250)⟩, ⟨16, true, (112087/500000)⟩, ⟨269, true, (214069/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-464771/1000000),[])]
def factor1 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-141389/250000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-481993/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-190079/250000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-369181/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-181759/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-196347/500000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-14919/50000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-779559/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-9691/62500),[])]
def factor13 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((64299/100000),[])]
def factor14 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor15 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-351257/1000000),[])]
def factor16 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-17779/100000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-169649/1000000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-184861/1000000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-368947/1000000),[])]
def factor21 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-112087/500000),[])]
def factor22 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-210643/500000),[])]
def factor24 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-355649/1000000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((827449/1000000),[]), (1,[3, 8])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-7563/62500),[])]
def factor27 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-335257/1000000),[])]
def factor29 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-152563/500000),[])]
def factor30 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((155099/1000000),[])]
def factor31 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-154939/1000000),[])]
def factor33 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-36007/125000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-178297/500000),[])]
def factor35 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((418693/1000000),[])]
def factor36 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-214069/1000000),[])]
def factor37 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-104233/500000),[])]
def factor38 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-10667/31250),[])]
def factor42 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-1151/6250),[])]
def factor43 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-340939/1000000),[])]
def factor44 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-277129/1000000),[])]
def factor45 : Polynomial := [(1,[2]),(-1,[4])]
def factor46 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor48 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, true, (464771/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((464771/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (141389/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((141389/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (481993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((481993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (190079/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((190079/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (369181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((369181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (181759/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((181759/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (196347/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((196347/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (14919/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((14919/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (779559/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((779559/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (9691/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((9691/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (64299/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((64299/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (351257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((351257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (17779/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((17779/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (169649/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((169649/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (184861/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((184861/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (368947/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((368947/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (112087/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((112087/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (210643/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((210643/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (355649/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((355649/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (172551/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((172551/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (7563/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((7563/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (335257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((335257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (152563/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((152563/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (155099/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((155099/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (154939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((154939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (36007/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((36007/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (178297/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((178297/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (418693/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((418693/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (214069/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((214069/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (104233/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((104233/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (10667/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((10667/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (1151/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((1151/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (340939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((340939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (277129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((277129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((160059/1000000),(455293/1000000)), ((144727/500000),(116181/250000)), ((163501/200000),(870487/1000000)), ((487023/1000000),(632239/1000000)), ((163501/200000),(870487/1000000)), ((178813/250000),(220/251)), ((90357/200000),(563553/1000000)), ((296499/1000000),(58233/125000)), ((396639/1000000),(469383/1000000)), ((137963/200000),(839297/1000000)), ((209403/250000),(982243/1000000)), ((160059/1000000),(320647/1000000)), ((31/251),(36499/200000)), ((21537/25000),1)]

def box0 : Box := [((31/251),(455293/1000000)), ((144727/500000),(558181/1000000)), ((328577/500000),(220/251)), ((487023/1000000),(220/251)), ((573861/1000000),(220/251)), ((544707/1000000),(220/251)), ((121033/500000),(184439/250000)), ((31/251),(149899/250000)), ((105951/500000),(161721/250000)), ((4403/8000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(273991/500000)), ((691809/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(425327/1000000)⟩, ⟨1,1,true,(144727/500000)⟩, ⟨1,4,true,(573861/1000000)⟩, ⟨2,3,true,(120909/250000)⟩, ⟨3,2,true,(328577/500000)⟩, ⟨4,0,false,(455293/1000000)⟩, ⟨4,5,true,(544707/1000000)⟩, ⟨5,3,true,(487023/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(455293/1000000)), ((144727/500000),(53607/100000)), ((328577/500000),(220/251)), ((487023/1000000),(220/251)), ((163501/200000),(220/251)), ((544707/1000000),(220/251)), ((121033/500000),(184439/250000)), ((31/251),(149899/250000)), ((105951/500000),(161721/250000)), ((4403/8000),(220/251)), ((702049/1000000),1), ((158421/1000000),(512977/1000000)), ((31/251),(36499/200000)), ((826721/1000000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(512977/1000000)⟩, ⟨6,12,false,(214233/500000)⟩, ⟨6,13,true,(2172/3125)⟩, ⟨7,11,true,(158421/1000000)⟩, ⟨8,1,false,(53607/100000)⟩, ⟨9,4,true,(163501/200000)⟩, ⟨9,12,false,(36499/200000)⟩, ⟨9,13,true,(826721/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(455293/1000000)), ((144727/500000),(53607/100000)), ((328577/500000),(870487/1000000)), ((487023/1000000),(632239/1000000)), ((163501/200000),(220/251)), ((178813/250000),(220/251)), ((121033/500000),(184439/250000)), ((31/251),(149899/250000)), ((105951/500000),(161721/250000)), ((4403/8000),(220/251)), ((209403/250000),(982243/1000000)), ((158421/1000000),(320647/1000000)), ((31/251),(36499/200000)), ((826721/1000000),1)]
def cutGroup2 : List Cut := [⟨10,5,true,(178813/250000)⟩, ⟨11,2,false,(870487/1000000)⟩, ⟨11,10,true,(33009/40000)⟩, ⟨12,10,true,(209403/250000)⟩, ⟨13,3,false,(632239/1000000)⟩, ⟨14,10,false,(982243/1000000)⟩, ⟨14,11,false,(224939/500000)⟩, ⟨15,11,false,(320647/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(455293/1000000)), ((144727/500000),(53607/100000)), ((328577/500000),(870487/1000000)), ((487023/1000000),(632239/1000000)), ((163501/200000),(220/251)), ((178813/250000),(220/251)), ((159291/500000),(4869/8000)), ((145989/500000),(240803/500000)), ((105951/500000),(161721/250000)), ((4403/8000),(220/251)), ((209403/250000),(982243/1000000)), ((158421/1000000),(320647/1000000)), ((31/251),(36499/200000)), ((21537/25000),1)]
def cutGroup3 : List Cut := [⟨16,13,true,(851391/1000000)⟩, ⟨17,13,true,(21537/25000)⟩, ⟨18,7,true,(145989/500000)⟩, ⟨19,6,false,(4869/8000)⟩, ⟨20,7,false,(510023/1000000)⟩, ⟨21,6,true,(18607/62500)⟩, ⟨22,6,true,(159291/500000)⟩, ⟨23,7,false,(240803/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(455293/1000000)), ((144727/500000),(116181/250000)), ((695217/1000000),(870487/1000000)), ((487023/1000000),(632239/1000000)), ((163501/200000),(220/251)), ((178813/250000),(220/251)), ((159291/500000),(4869/8000)), ((145989/500000),(240803/500000)), ((158879/500000),(123441/200000)), ((612097/1000000),(839297/1000000)), ((209403/250000),(982243/1000000)), ((158421/1000000),(320647/1000000)), ((31/251),(36499/200000)), ((21537/25000),1)]
def cutGroup4 : List Cut := [⟨24,1,false,(116181/250000)⟩, ⟨24,2,true,(695217/1000000)⟩, ⟨24,9,true,(612097/1000000)⟩, ⟨25,8,false,(126703/200000)⟩, ⟨26,9,false,(839297/1000000)⟩, ⟨27,8,true,(65123/250000)⟩, ⟨28,8,true,(158879/500000)⟩, ⟨29,8,false,(123441/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(455293/1000000)), ((144727/500000),(116181/250000)), ((695217/1000000),(870487/1000000)), ((487023/1000000),(632239/1000000)), ((163501/200000),(220/251)), ((178813/250000),(220/251)), ((423601/1000000),(23413/40000)), ((145989/500000),(240803/500000)), ((4483/12500),(103787/200000)), ((636209/1000000),(839297/1000000)), ((209403/250000),(982243/1000000)), ((158421/1000000),(320647/1000000)), ((31/251),(36499/200000)), ((21537/25000),1)]
def cutGroup5 : List Cut := [⟨30,9,true,(636209/1000000)⟩, ⟨31,6,true,(410107/1000000)⟩, ⟨32,8,false,(596861/1000000)⟩, ⟨33,6,false,(23413/40000)⟩, ⟨34,8,false,(103787/200000)⟩, ⟨35,8,true,(88581/250000)⟩, ⟨36,6,true,(423601/1000000)⟩, ⟨37,8,true,(4483/12500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(455293/1000000)), ((144727/500000),(116181/250000)), ((163501/200000),(870487/1000000)), ((487023/1000000),(632239/1000000)), ((163501/200000),(220/251)), ((178813/250000),(220/251)), ((90357/200000),(563553/1000000)), ((296499/1000000),(58233/125000)), ((396639/1000000),(469383/1000000)), ((137963/200000),(839297/1000000)), ((209403/250000),(982243/1000000)), ((158421/1000000),(320647/1000000)), ((31/251),(36499/200000)), ((21537/25000),1)]
def cutGroup6 : List Cut := [⟨38,9,true,(137963/200000)⟩, ⟨39,7,false,(58233/125000)⟩, ⟨40,6,false,(563553/1000000)⟩, ⟨41,8,true,(396639/1000000)⟩, ⟨42,7,true,(296499/1000000)⟩, ⟨43,8,false,(469383/1000000)⟩, ⟨44,6,true,(90357/200000)⟩, ⟨45,2,true,(163501/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨45,4,false,(870487/1000000)⟩, ⟨46,0,true,(160059/1000000)⟩, ⟨47,11,true,(160059/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor48.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor48 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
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
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  exact coordinate_false p hbox hs hstate98


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpp
