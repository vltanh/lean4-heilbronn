module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmm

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((237364047467/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((228059846917/3921875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9881801766673/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((145410001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13193363926231/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((166182851481629/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨589, false, (43898356731/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,3,4) true (5241569629/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5241569629/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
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
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2611937041581/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2611937041581/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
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
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(1,[234, 126]), (-1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 39, 36], ⟨346, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [54, 41, 52, 47, 8], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [63, 32, 55, 40, 5], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 3, [36, 30, 35, 32, 2], ⟨138, true, (104071/1000000)⟩⟩, ⟨.polynomial 4, [1, 30, 48, 36, 14], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 5, [42, 45, 29, 60, 41, 48, 15], ⟨126, true, (127571/1000000)⟩⟩, ⟨.polynomial 6, [39, 46, 30, 3, 35, 53, 11], ⟨346, true, (62249/500000)⟩⟩, ⟨.polynomial 7, [38, 47, 27, 4, 36, 51, 12], ⟨356, true, (175753/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (175753/1000000)⟩, ⟨346, true, (62249/500000)⟩, ⟨126, true, (127571/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨138, true, (104071/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨346, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 44, 37, 68, 6, 45, 12], ⟨16, true, (1703/12500)⟩⟩, ⟨.polynomial 9, [59, 44, 35, 66, 53, 45, 19], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 10, [70, 2, 46, 63, 67, 44, 13], ⟨46, true, (13847/100000)⟩⟩, ⟨.polynomial 11, [0, 7, 51, 44, 58, 40, 23], ⟨468, true, (61393/500000)⟩⟩, ⟨.polynomial 12, [58, 8, 52, 43, 56, 41, 24], ⟨568, true, (203423/1000000)⟩⟩, ⟨.polynomial 13, [11, 4, 42], ⟨13, true, (332479/1000000)⟩⟩, ⟨.polynomial 14, [12, 55, 42], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 15, [4, 55, 3], ⟨48, true, (22141/62500)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (22141/62500)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (332479/1000000)⟩, ⟨568, true, (203423/1000000)⟩, ⟨468, true, (61393/500000)⟩, ⟨46, true, (13847/100000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (1703/12500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 6, 8], ⟨235, true, (100103/250000)⟩⟩, ⟨.polynomial 17, [56, 11, 46], ⟨123, true, (313571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [31, 10, 64, 16, 2, 50, 44], ⟨468, true, (72693/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [29, 0, 59, 8, 30, 21], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [27, 7, 60, 66, 81, 3, 58], ⟨236, true, (125617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,9, true⟩, [28, 8, 61, 67, 30, 46, 22], ⟨469, false, (695033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,9, true⟩, [29, 9, 62, 68, 28, 22], ⟨569, false, (153579/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [27, 16, 59, 2, 81, 9, 72], ⟨16, true, (162147/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (162147/1000000)⟩, ⟨569, false, (153579/250000)⟩, ⟨469, false, (695033/1000000)⟩, ⟨236, true, (125617/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨468, true, (72693/500000)⟩, ⟨123, true, (313571/1000000)⟩, ⟨235, true, (100103/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [28, 17, 60, 3, 80, 9, 72], ⟨67, true, (30163/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [29, 18, 61, 4, 7, 62], ⟨126, true, (134573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [30, 19, 62, 5, 30], ⟨346, false, (441373/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 43, 49, 50, 52, 46, 44], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 43, 49, 50, 77, 4, 70], ⟨17, true, (6357/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [6, 44, 1, 47, 88, 86, 83], ⟨27, true, (25811/250000)⟩⟩, ⟨.polynomial 18, [78, 1, 53], ⟨14, true, (15657/50000)⟩⟩, ⟨.polynomial 19, [20, 71, 12], ⟨48, true, (47107/125000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (47107/125000)⟩, ⟨14, true, (15657/50000)⟩, ⟨27, true, (25811/250000)⟩, ⟨17, true, (6357/50000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨346, false, (441373/1000000)⟩, ⟨126, true, (134573/1000000)⟩, ⟨67, true, (30163/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨48, true, (47107/125000)⟩, ⟨14, true, (15657/50000)⟩, ⟨27, true, (25811/250000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨346, false, (441373/1000000)⟩, ⟨126, true, (134573/1000000)⟩, ⟨67, true, (30163/250000)⟩, ⟨16, true, (162147/1000000)⟩, ⟨236, true, (125617/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨468, true, (72693/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (43898356731/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 27, 29, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 76, 77, 80, 82, 85, 86, 89, 90, 91, 92, 93] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 20, [52, 6, 29], ⟨56, true, (76663/250000)⟩⟩, ⟨.polynomial 21, [9, 6, 41], ⟨123, true, (35319/100000)⟩⟩, ⟨.polynomial 22, [31, 5, 29], ⟨569, true, (305209/1000000)⟩⟩, ⟨.polynomial 1, [58, 52, 15, 2, 22], ⟨36, true, (107643/1000000)⟩⟩, ⟨.polynomial 23, [2, 50, 12, 51, 20], ⟨126, true, (35039/250000)⟩⟩, ⟨.polynomial 2, [66, 16, 60, 53, 20], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 3, [49, 44, 48, 46, 10], ⟨138, true, (55881/500000)⟩⟩, ⟨.polynomial 4, [1, 44, 58, 49, 29], ⟨358, true, (97791/1000000)⟩⟩]
def state4 : List Endpoint := [⟨358, true, (97791/1000000)⟩, ⟨138, true, (55881/500000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨126, true, (35039/250000)⟩, ⟨36, true, (107643/1000000)⟩, ⟨569, true, (305209/1000000)⟩, ⟨123, true, (35319/100000)⟩, ⟨56, true, (76663/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 6, [51, 57, 43, 2, 48, 8, 25], ⟨346, true, (171/1250)⟩⟩, ⟨.polynomial 7, [50, 58, 40, 3, 49, 60, 26], ⟨356, true, (175969/1000000)⟩⟩, ⟨.polynomial 24, [54, 67, 64, 18, 65, 56, 36], ⟨256, true, (66753/500000)⟩⟩, ⟨.polynomial 10, [71, 1, 57, 66, 68, 55, 26], ⟨46, true, (34629/250000)⟩⟩, ⟨.polynomial 12, [11, 5, 61, 53, 63, 52, 36], ⟨568, true, (211357/1000000)⟩⟩, ⟨.polynomial 13, [9, 20, 53], ⟨13, true, (36279/100000)⟩⟩, ⟨.polynomial 14, [10, 20, 53], ⟨37, true, (64259/200000)⟩⟩, ⟨.polynomial 15, [3, 64, 25], ⟨48, true, (188451/500000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (188451/500000)⟩, ⟨37, true, (64259/200000)⟩, ⟨13, true, (36279/100000)⟩, ⟨568, true, (211357/1000000)⟩, ⟨46, true, (34629/250000)⟩, ⟨256, true, (66753/500000)⟩, ⟨356, true, (175969/1000000)⟩, ⟨346, true, (171/1250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 16, [24, 5, 6], ⟨235, true, (108773/250000)⟩⟩, ⟨.polynomial 17, [25, 12, 57], ⟨123, true, (358773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [43, 8, 17, 14, 2, 60, 55], ⟨468, true, (149997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [38, 6, 68, 18, 80, 2, 67], ⟨236, true, (129297/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,9, true⟩, [39, 7, 69, 19, 41, 56, 34], ⟨469, false, (86317/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,9, true⟩, [40, 8, 70, 20, 39, 34], ⟨569, false, (613983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 13, 68, 2, 80, 8, 23], ⟨16, true, (174143/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 14, 69, 3, 25, 8, 76], ⟨67, true, (31823/250000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (31823/250000)⟩, ⟨16, true, (174143/1000000)⟩, ⟨569, false, (613983/1000000)⟩, ⟨469, false, (86317/125000)⟩, ⟨236, true, (129297/1000000)⟩, ⟨468, true, (149997/1000000)⟩, ⟨123, true, (358773/1000000)⟩, ⟨235, true, (108773/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [40, 15, 70, 4, 6, 71], ⟨126, true, (143591/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [34, 53, 58, 59, 61, 55, 22], ⟨579, true, (61451/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 53, 58, 59, 27, 3, 76], ⟨17, true, (16697/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [5, 54, 1, 56, 86, 84, 83], ⟨27, true, (413/4000)⟩⟩, ⟨.polynomial 18, [81, 1, 62], ⟨14, true, (39947/125000)⟩⟩, ⟨.polynomial 19, [17, 78, 10], ⟨48, true, (381513/1000000)⟩⟩, ⟨.polynomial 20, [82, 6, 59], ⟨56, true, (78323/250000)⟩⟩, ⟨.polynomial 21, [11, 6, 71], ⟨123, true, (5717/15625)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (5717/15625)⟩, ⟨56, true, (78323/250000)⟩, ⟨48, true, (381513/1000000)⟩, ⟨14, true, (39947/125000)⟩, ⟨27, true, (413/4000)⟩, ⟨17, true, (16697/125000)⟩, ⟨579, true, (61451/500000)⟩, ⟨126, true, (143591/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨123, true, (5717/15625)⟩, ⟨56, true, (78323/250000)⟩, ⟨48, true, (381513/1000000)⟩, ⟨14, true, (39947/125000)⟩, ⟨27, true, (413/4000)⟩, ⟨579, true, (61451/500000)⟩, ⟨67, true, (31823/250000)⟩, ⟨16, true, (174143/1000000)⟩, ⟨236, true, (129297/1000000)⟩, ⟨468, true, (149997/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨589, false, (43898356731/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 8, 9, 12, 13, 24, 26, 41, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 22, [29, 5, 27], ⟨569, true, (154451/500000)⟩⟩, ⟨.polynomial 1, [56, 50, 12, 2, 20], ⟨36, true, (108587/1000000)⟩⟩, ⟨.polynomial 23, [2, 48, 10, 49, 18], ⟨126, true, (144593/1000000)⟩⟩, ⟨.polynomial 2, [64, 13, 58, 51, 18], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 25, [4, 46, 52, 47, 20], ⟨138, true, (56597/500000)⟩⟩, ⟨.polynomial 4, [1, 42, 56, 47, 27], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 6, [49, 55, 41, 2, 46, 8, 23], ⟨346, true, (68689/500000)⟩⟩, ⟨.polynomial 7, [48, 56, 38, 3, 47, 58, 24], ⟨356, true, (175973/1000000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (175973/1000000)⟩, ⟨346, true, (68689/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨138, true, (56597/500000)⟩, ⟨38, true, (1528/15625)⟩, ⟨126, true, (144593/1000000)⟩, ⟨36, true, (108587/1000000)⟩, ⟨569, true, (154451/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [52, 65, 62, 16, 63, 54, 34], ⟨256, true, (6737/50000)⟩⟩, ⟨.polynomial 10, [69, 1, 55, 64, 66, 53, 24], ⟨46, true, (138517/1000000)⟩⟩, ⟨.polynomial 12, [11, 5, 59, 51, 61, 50, 34], ⟨568, true, (213161/1000000)⟩⟩, ⟨.polynomial 13, [9, 18, 51], ⟨13, true, (37573/100000)⟩⟩, ⟨.polynomial 14, [10, 18, 51], ⟨37, true, (328879/1000000)⟩⟩, ⟨.polynomial 15, [3, 62, 22], ⟨48, true, (190757/500000)⟩⟩, ⟨.polynomial 16, [22, 5, 6], ⟨235, true, (44001/100000)⟩⟩, ⟨.polynomial 17, [23, 12, 55], ⟨123, true, (36689/100000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (36689/100000)⟩, ⟨235, true, (44001/100000)⟩, ⟨48, true, (190757/500000)⟩, ⟨37, true, (328879/1000000)⟩, ⟨13, true, (37573/100000)⟩, ⟨568, true, (213161/1000000)⟩, ⟨46, true, (138517/1000000)⟩, ⟨256, true, (6737/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [41, 8, 17, 14, 2, 58, 53], ⟨468, true, (37731/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [36, 6, 66, 18, 78, 2, 65], ⟨236, true, (129819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [37, 7, 67, 19, 43, 12], ⟨356, false, (27203/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,9, true⟩, [38, 8, 68, 20, 40, 55, 33], ⟨469, false, (43091/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,9, true⟩, [39, 9, 69, 21, 38, 33], ⟨569, false, (613907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 14, 67, 3, 79, 9, 24], ⟨16, true, (177407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 15, 68, 4, 26, 9, 75], ⟨67, true, (128371/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [39, 16, 69, 5, 7, 70], ⟨126, true, (14511/100000)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (14511/100000)⟩, ⟨67, true, (128371/1000000)⟩, ⟨16, true, (177407/1000000)⟩, ⟨569, false, (613907/1000000)⟩, ⟨469, false, (43091/62500)⟩, ⟨356, false, (27203/62500)⟩, ⟨236, true, (129819/1000000)⟩, ⟨468, true, (37731/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [36, 52, 57, 58, 60, 54, 23], ⟨579, true, (123423/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 52, 57, 58, 28, 3, 75], ⟨17, true, (33737/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [5, 53, 1, 55, 85, 83, 82], ⟨27, true, (103251/1000000)⟩⟩, ⟨.polynomial 18, [80, 1, 61], ⟨14, true, (80237/250000)⟩⟩, ⟨.polynomial 19, [18, 77, 11], ⟨48, true, (382441/1000000)⟩⟩, ⟨.polynomial 20, [81, 6, 58], ⟨56, true, (314371/1000000)⟩⟩, ⟨.polynomial 21, [12, 6, 70], ⟨123, true, (367929/1000000)⟩⟩, ⟨.polynomial 22, [60, 6, 58], ⟨569, true, (309423/1000000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (309423/1000000)⟩, ⟨123, true, (367929/1000000)⟩, ⟨56, true, (314371/1000000)⟩, ⟨48, true, (382441/1000000)⟩, ⟨14, true, (80237/250000)⟩, ⟨27, true, (103251/1000000)⟩, ⟨17, true, (33737/250000)⟩, ⟨579, true, (123423/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨569, true, (309423/1000000)⟩, ⟨123, true, (367929/1000000)⟩, ⟨56, true, (314371/1000000)⟩, ⟨48, true, (382441/1000000)⟩, ⟨14, true, (80237/250000)⟩, ⟨27, true, (103251/1000000)⟩, ⟨67, true, (128371/1000000)⟩, ⟨16, true, (177407/1000000)⟩, ⟨356, false, (27203/62500)⟩, ⟨236, true, (129819/1000000)⟩, ⟨46, true, (138517/1000000)⟩, ⟨356, true, (175973/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨146, false, (659989/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 9, 10, 13, 14, 22, 24, 26, 28, 44, 46, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 93] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [52, 46, 13, 2, 18], ⟨36, true, (108711/1000000)⟩⟩, ⟨.polynomial 23, [2, 44, 10, 45, 17], ⟨126, true, (145257/1000000)⟩⟩, ⟨.polynomial 26, [40, 37, 14, 39, 10], ⟨138, true, (57179/500000)⟩⟩, ⟨.polynomial 6, [43, 49, 35, 16, 40, 6, 20], ⟨346, true, (137493/1000000)⟩⟩, ⟨.polynomial 24, [45, 57, 55, 13, 56, 47, 28], ⟨256, true, (26983/200000)⟩⟩, ⟨.polynomial 12, [7, 2, 51, 43, 53, 42, 27], ⟨568, true, (213901/1000000)⟩⟩, ⟨.polynomial 13, [5, 13, 43], ⟨13, true, (189559/500000)⟩⟩, ⟨.polynomial 14, [6, 13, 43], ⟨37, true, (165041/500000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (165041/500000)⟩, ⟨13, true, (189559/500000)⟩, ⟨568, true, (213901/1000000)⟩, ⟨256, true, (26983/200000)⟩, ⟨346, true, (137493/1000000)⟩, ⟨138, true, (57179/500000)⟩, ⟨126, true, (145257/1000000)⟩, ⟨36, true, (108711/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [26, 54, 2], ⟨56, false, (284797/500000)⟩⟩, ⟨.polynomial 16, [18, 4, 20], ⟨235, true, (440707/1000000)⟩⟩, ⟨.polynomial 17, [19, 8, 47], ⟨123, true, (92019/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [34, 22, 13, 10, 14, 50, 45], ⟨468, true, (15111/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [3, 39, 18, 61, 64, 23], ⟨357, true, (35511/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [31, 7, 59, 15, 68, 3, 58], ⟨236, true, (129893/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [32, 8, 60, 16, 37, 26], ⟨356, false, (434049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,9, true⟩, [33, 9, 61, 17, 35, 48, 30], ⟨469, false, (689281/1000000)⟩⟩]
def state13 : List Endpoint := [⟨469, false, (689281/1000000)⟩, ⟨356, false, (434049/1000000)⟩, ⟨236, true, (129893/1000000)⟩, ⟨357, true, (35511/250000)⟩, ⟨468, true, (15111/100000)⟩, ⟨123, true, (92019/250000)⟩, ⟨235, true, (440707/1000000)⟩, ⟨56, false, (284797/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [32, 12, 59, 2, 70, 9, 20], ⟨16, true, (178179/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [33, 13, 60, 3, 22, 9, 67], ⟨67, true, (128543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [34, 14, 61, 4, 7, 62], ⟨126, true, (145331/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 45, 49, 50, 52, 47, 19], ⟨579, true, (15437/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 45, 49, 50, 24, 3, 67], ⟨17, true, (8453/62500)⟩⟩, ⟨.polynomial 28, [20, 4, 58], ⟨13, true, (37989/100000)⟩⟩, ⟨.polynomial 18, [72, 1, 53], ⟨14, true, (10039/31250)⟩⟩, ⟨.polynomial 19, [33, 69, 11], ⟨48, true, (382627/1000000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (382627/1000000)⟩, ⟨14, true, (10039/31250)⟩, ⟨13, true, (37989/100000)⟩, ⟨17, true, (8453/62500)⟩, ⟨579, true, (15437/125000)⟩, ⟨126, true, (145331/1000000)⟩, ⟨67, true, (128543/1000000)⟩, ⟨16, true, (178179/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [73, 6, 51], ⟨56, true, (314543/1000000)⟩⟩, ⟨.polynomial 21, [11, 6, 62], ⟨123, true, (11507/31250)⟩⟩, ⟨.polynomial 22, [53, 6, 51], ⟨569, true, (38687/125000)⟩⟩, ⟨.polynomial 1, [79, 73, 40, 2, 45], ⟨36, true, (10873/100000)⟩⟩, ⟨.polynomial 23, [2, 71, 14, 72, 44], ⟨126, true, (145351/1000000)⟩⟩, ⟨.polynomial 26, [67, 64, 41, 66, 14], ⟨138, true, (57337/500000)⟩⟩, ⟨.polynomial 29, [8, 58, 77, 68, 49], ⟨139, true, (115167/1000000)⟩⟩, ⟨.polynomial 6, [71, 77, 63, 44, 68, 7, 48], ⟨346, true, (34379/250000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (34379/250000)⟩, ⟨139, true, (115167/1000000)⟩, ⟨138, true, (57337/500000)⟩, ⟨126, true, (145351/1000000)⟩, ⟨36, true, (10873/100000)⟩, ⟨569, true, (38687/125000)⟩, ⟨123, true, (11507/31250)⟩, ⟨56, true, (314543/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [73, 85, 83, 18, 84, 75, 56], ⟨256, true, (6747/50000)⟩⟩, ⟨.polynomial 12, [8, 3, 79, 71, 81, 70, 55], ⟨568, true, (214081/1000000)⟩⟩, ⟨.polynomial 13, [6, 17, 71], ⟨13, true, (379909/1000000)⟩⟩, ⟨.polynomial 14, [7, 17, 71], ⟨37, true, (330273/1000000)⟩⟩, ⟨.polynomial 16, [22, 3, 47], ⟨235, true, (220403/500000)⟩⟩, ⟨.polynomial 17, [23, 8, 74], ⟨123, true, (92061/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 49, 13, 10, 14, 77, 72], ⟨468, true, (37787/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 26, 88, 3, 86, 8, 67], ⟨179, true, (11919/125000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (11919/125000)⟩, ⟨468, true, (37787/250000)⟩, ⟨123, true, (92061/250000)⟩, ⟨235, true, (220403/500000)⟩, ⟨37, true, (330273/1000000)⟩, ⟨13, true, (379909/1000000)⟩, ⟨568, true, (214081/1000000)⟩, ⟨256, true, (6747/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨179, true, (11919/125000)⟩, ⟨468, true, (37787/250000)⟩, ⟨123, true, (92061/250000)⟩, ⟨235, true, (220403/500000)⟩, ⟨37, true, (330273/1000000)⟩, ⟨13, true, (379909/1000000)⟩, ⟨568, true, (214081/1000000)⟩, ⟨346, true, (34379/250000)⟩, ⟨569, true, (38687/125000)⟩, ⟨56, true, (314543/1000000)⟩, ⟨14, true, (10039/31250)⟩, ⟨27, true, (103251/1000000)⟩, ⟨46, true, (138517/1000000)⟩, ⟨356, true, (175973/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨146, false, (659989/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 13, 15, 17, 45, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [20, 6, 47, 9, 56, 3, 46], ⟨236, true, (129903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [21, 7, 48, 10, 25, 15], ⟨356, false, (433857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,9, true⟩, [22, 8, 49, 11, 23, 36, 19], ⟨469, false, (689253/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [21, 10, 47, 2, 58, 8, 13], ⟨16, true, (178353/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [22, 11, 48, 3, 15, 8, 55], ⟨67, true, (12857/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [23, 12, 49, 4, 7, 50], ⟨126, true, (145361/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 33, 37, 38, 40, 35, 14], ⟨579, true, (61753/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 33, 37, 38, 17, 3, 55], ⟨17, true, (135313/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (135313/1000000)⟩, ⟨579, true, (61753/500000)⟩, ⟨126, true, (145361/1000000)⟩, ⟨67, true, (12857/100000)⟩, ⟨16, true, (178353/1000000)⟩, ⟨469, false, (689253/1000000)⟩, ⟨356, false, (433857/1000000)⟩, ⟨236, true, (129903/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [59, 0, 40], ⟨14, true, (321313/1000000)⟩⟩, ⟨.polynomial 19, [21, 56, 10], ⟨48, true, (76533/200000)⟩⟩, ⟨.polynomial 20, [60, 5, 38], ⟨56, true, (31457/100000)⟩⟩, ⟨.polynomial 21, [10, 5, 49], ⟨123, true, (46033/125000)⟩⟩, ⟨.polynomial 22, [40, 5, 38], ⟨569, true, (154753/500000)⟩⟩, ⟨.polynomial 1, [66, 60, 28, 2, 33], ⟨36, true, (108733/1000000)⟩⟩, ⟨.polynomial 23, [2, 58, 13, 59, 32], ⟨126, true, (36341/250000)⟩⟩, ⟨.polynomial 26, [54, 51, 29, 53, 13], ⟨138, true, (4589/40000)⟩⟩]
def state18 : List Endpoint := [⟨138, true, (4589/40000)⟩, ⟨126, true, (36341/250000)⟩, ⟨36, true, (108733/1000000)⟩, ⟨569, true, (154753/500000)⟩, ⟨123, true, (46033/125000)⟩, ⟨56, true, (31457/100000)⟩, ⟨48, true, (76533/200000)⟩, ⟨14, true, (321313/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 6, [57, 63, 49, 31, 54, 6, 35], ⟨346, true, (1719/12500)⟩⟩, ⟨.polynomial 24, [59, 71, 69, 16, 70, 61, 42], ⟨256, true, (4217/31250)⟩⟩, ⟨.polynomial 12, [7, 2, 65, 57, 67, 56, 41], ⟨568, true, (21411/100000)⟩⟩, ⟨.polynomial 30, [64, 45, 4, 49, 63, 19, 35], ⟨279, true, (50419/500000)⟩⟩, ⟨.polynomial 13, [6, 16, 58], ⟨13, true, (190043/500000)⟩⟩, ⟨.polynomial 14, [7, 16, 58], ⟨37, true, (330303/1000000)⟩⟩, ⟨.polynomial 16, [21, 4, 35], ⟨235, true, (22041/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 36, 12, 9, 13, 63, 58], ⟨468, true, (30231/200000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (30231/200000)⟩, ⟨235, true, (22041/50000)⟩, ⟨37, true, (330303/1000000)⟩, ⟨13, true, (190043/500000)⟩, ⟨279, true, (50419/500000)⟩, ⟨568, true, (21411/100000)⟩, ⟨256, true, (4217/31250)⟩, ⟨346, true, (1719/12500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [46, 56, 16, 75, 78, 68, 9], ⟨267, true, (99467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 6, 72, 14, 81, 2, 71], ⟨236, true, (25981/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,9, true⟩, [46, 7, 73, 15, 47, 60, 43], ⟨469, false, (21539/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [45, 10, 71, 1, 82, 6, 18], ⟨16, true, (22299/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 11, 72, 2, 39, 6, 79], ⟨67, true, (64287/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [45, 56, 60, 61, 63, 58, 16], ⟨579, true, (30877/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 56, 60, 61, 21, 2, 78], ⟨17, true, (4229/31250)⟩⟩, ⟨.polynomial 18, [82, 0, 63], ⟨14, true, (20083/62500)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (20083/62500)⟩, ⟨17, true, (4229/31250)⟩, ⟨579, true, (30877/250000)⟩, ⟨67, true, (64287/500000)⟩, ⟨16, true, (22299/125000)⟩, ⟨469, false, (21539/31250)⟩, ⟨236, true, (25981/200000)⟩, ⟨267, true, (99467/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨14, true, (20083/62500)⟩, ⟨579, true, (30877/250000)⟩, ⟨67, true, (64287/500000)⟩, ⟨16, true, (22299/125000)⟩, ⟨469, false, (21539/31250)⟩, ⟨236, true, (25981/200000)⟩, ⟨267, true, (99467/1000000)⟩, ⟨468, true, (30231/200000)⟩, ⟨279, true, (50419/500000)⟩, ⟨256, true, (4217/31250)⟩, ⟨27, true, (103251/1000000)⟩, ⟨46, true, (138517/1000000)⟩, ⟨356, true, (175973/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 2, 3, 4, 5, 6, 7, 8, 12, 14, 43, 44, 45, 46, 47, 50, 51, 52, 56, 58, 60, 61, 62, 63, 64, 65, 67, 69, 70, 72, 73, 75, 76, 79, 80, 81, 82, 83, 85, 87] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 19, [11, 33, 7], ⟨48, true, (23917/62500)⟩⟩, ⟨.polynomial 20, [37, 3, 21], ⟨56, true, (157287/500000)⟩⟩, ⟨.polynomial 31, [7, 11, 14], ⟨235, true, (220411/500000)⟩⟩, ⟨.polynomial 32, [8, 9, 30], ⟨237, true, (80593/250000)⟩⟩, ⟨.polynomial 22, [24, 5, 23], ⟨569, true, (77377/250000)⟩⟩, ⟨.polynomial 1, [43, 38, 19, 3, 22], ⟨36, true, (54367/500000)⟩⟩, ⟨.polynomial 6, [36, 39, 31, 20, 34, 5, 22], ⟨346, true, (137521/1000000)⟩⟩, ⟨.polynomial 13, [1, 10, 35], ⟨13, true, (190063/500000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (190063/500000)⟩, ⟨346, true, (137521/1000000)⟩, ⟨36, true, (54367/500000)⟩, ⟨569, true, (77377/250000)⟩, ⟨237, true, (80593/250000)⟩, ⟨235, true, (220411/500000)⟩, ⟨56, true, (157287/500000)⟩, ⟨48, true, (23917/62500)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 14, [2, 10, 35], ⟨37, true, (82577/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [27, 21, 7, 3, 8, 38, 35], ⟨468, true, (151157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [25, 3, 42, 15, 49, 2, 10], ⟨16, true, (223/1250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [26, 4, 43, 16, 21, 2, 48], ⟨67, true, (5143/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [16, 31, 34, 35, 12, 1, 46], ⟨17, true, (135331/1000000)⟩⟩, ⟨.polynomial 28, [7, 2, 41], ⟨13, true, (190067/500000)⟩⟩, ⟨.polynomial 18, [51, 1, 38], ⟨14, true, (321331/1000000)⟩⟩, ⟨.polynomial 19, [26, 48, 5], ⟨48, true, (191337/500000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (191337/500000)⟩, ⟨14, true, (321331/1000000)⟩, ⟨13, true, (190067/500000)⟩, ⟨17, true, (135331/1000000)⟩, ⟨67, true, (5143/40000)⟩, ⟨16, true, (223/1250)⟩, ⟨468, true, (151157/1000000)⟩, ⟨37, true, (82577/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [48, 47, 6], ⟨248, true, (337157/1000000)⟩⟩, ⟨.polynomial 6, [47, 50, 42, 31, 45, 1, 33], ⟨346, true, (68761/500000)⟩⟩, ⟨.polynomial 34, [31, 6, 53, 45, 32, 38, 36], ⟨678, true, (49179/500000)⟩⟩, ⟨.polynomial 35, [7, 52, 0], ⟨78, true, (319933/1000000)⟩⟩, ⟨.polynomial 36, [25, 52, 2], ⟨234, true, (360427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [36, 3, 53, 26, 60, 7, 6], ⟨16, true, (89201/500000)⟩⟩, ⟨.polynomial 28, [16, 0, 50], ⟨13, true, (47517/125000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (47517/125000)⟩, ⟨16, true, (89201/500000)⟩, ⟨234, true, (360427/1000000)⟩, ⟨78, true, (319933/1000000)⟩, ⟨678, true, (49179/500000)⟩, ⟨346, true, (68761/500000)⟩, ⟨248, true, (337157/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-47517/125000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-191337/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-360427/1000000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-220411/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-337157/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-25981/200000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-77377/250000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-80593/250000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-50419/500000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-99467/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-319933/1000000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor20 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state23, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (47517/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((47517/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (191337/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((191337/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (360427/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((360427/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (220411/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((220411/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (337157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((337157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (25981/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((25981/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (77377/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((77377/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (80593/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((80593/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (50419/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((50419/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (99467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((99467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (319933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((319933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(380603/1000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((294981/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(481459/1000000)), ((101431/125000),1)]

def box0 : Box := [((31/251),(221397/500000)), ((31/251),(435673/1000000)), ((1671/3125),(220/251)), ((506179/1000000),(220/251)), ((23343/55000),(220/251)), ((278603/500000),(220/251)), ((255929/1000000),(161721/250000)), ((31/251),(514461/1000000)), ((105287/500000),(713673/1000000)), ((370523/1000000),(156699/200000)), ((371627/500000),1), ((31/251),(493821/1000000)), ((31/251),(527469/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(221397/500000)⟩, ⟨0,5,true,(278603/500000)⟩, ⟨1,3,true,(506179/1000000)⟩, ⟨1,11,false,(493821/1000000)⟩, ⟨2,10,true,(371627/500000)⟩, ⟨3,1,false,(1454/3125)⟩, ⟨3,2,true,(1671/3125)⟩, ⟨4,1,false,(435673/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(221397/500000)), ((31/251),(435673/1000000)), ((564327/1000000),(220/251)), ((508171/1000000),(220/251)), ((23343/55000),(220/251)), ((278603/500000),(220/251)), ((255929/1000000),(597871/1000000)), ((172519/1000000),(514461/1000000)), ((105287/500000),(713673/1000000)), ((428123/1000000),(156699/200000)), ((371627/500000),1), ((31/251),(491829/1000000)), ((31/251),(251229/500000)), ((90713/125000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(564327/1000000)⟩, ⟨5,3,true,(508171/1000000)⟩, ⟨5,11,false,(491829/1000000)⟩, ⟨6,13,true,(90713/125000)⟩, ⟨7,7,true,(172519/1000000)⟩, ⟨8,12,false,(251229/500000)⟩, ⟨9,6,false,(597871/1000000)⟩, ⟨10,9,true,(428123/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(221397/500000)), ((31/251),(81261/250000)), ((564327/1000000),(220/251)), ((149023/250000),(220/251)), ((23343/55000),(220/251)), ((278603/500000),(220/251)), ((89223/200000),(597871/1000000)), ((43301/200000),(514461/1000000)), ((121033/500000),(138241/200000)), ((428123/1000000),(156699/200000)), ((371627/500000),1), ((31/251),(491829/1000000)), ((31/251),(251229/500000)), ((90713/125000),1)]
def cutGroup2 : List Cut := [⟨11,8,true,(224343/1000000)⟩, ⟨12,6,true,(136331/500000)⟩, ⟨13,8,false,(138241/200000)⟩, ⟨14,8,true,(121033/500000)⟩, ⟨15,7,true,(43301/200000)⟩, ⟨16,1,false,(81261/250000)⟩, ⟨16,3,true,(149023/250000)⟩, ⟨16,6,true,(89223/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(221397/500000)), ((31/251),(81261/250000)), ((164581/250000),(220/251)), ((149023/250000),(220/251)), ((149023/250000),(220/251)), ((149023/250000),(220/251)), ((89223/200000),(597871/1000000)), ((43301/200000),(368261/1000000)), ((121033/500000),(138241/200000)), ((115879/250000),(156699/200000)), ((812573/1000000),1), ((31/251),(429657/1000000)), ((31/251),(251229/500000)), ((90713/125000),1)]
def cutGroup3 : List Cut := [⟨16,7,false,(368261/1000000)⟩, ⟨17,9,true,(221719/500000)⟩, ⟨18,5,true,(149023/250000)⟩, ⟨19,2,true,(164581/250000)⟩, ⟨20,9,true,(115879/250000)⟩, ⟨21,4,true,(149023/250000)⟩, ⟨2,11,false,(429657/1000000)⟩, ⟨22,10,true,(812573/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(221397/500000)), ((31/251),(81261/250000)), ((733371/1000000),(220/251)), ((149023/250000),(220/251)), ((149023/250000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((275559/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((812573/1000000),1), ((31/251),(429657/1000000)), ((31/251),(481459/1000000)), ((75911/100000),1)]
def cutGroup4 : List Cut := [⟨6,13,true,(75911/100000)⟩, ⟨8,12,false,(481459/1000000)⟩, ⟨9,2,true,(733371/1000000)⟩, ⟨9,5,true,(328507/500000)⟩, ⟨9,6,false,(110777/200000)⟩, ⟨9,7,false,(12971/40000)⟩, ⟨13,8,false,(83581/125000)⟩, ⟨14,8,true,(275559/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(197321/500000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((294981/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(481459/1000000)), ((101431/125000),1)]
def cutGroup5 : List Cut := [⟨15,0,false,(197321/500000)⟩, ⟨15,11,false,(365079/1000000)⟩, ⟨16,1,false,(266629/1000000)⟩, ⟨16,3,true,(328507/500000)⟩, ⟨21,4,true,(328507/500000)⟩, ⟨22,10,true,(175409/200000)⟩, ⟨6,13,true,(101431/125000)⟩, ⟨14,8,true,(294981/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨15,0,false,(380603/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state23, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  exact coordinate_bounds p hbox hs hstate23


end Stage0

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmm
