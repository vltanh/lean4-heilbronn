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

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨278, false, (21293558803/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (407734084119/627500000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,7,8) false (21293558803/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((21293558803/31500500000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (407734084119/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((407734084119/627500000000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52504236289/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52504236289/63001000000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 63, 57], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [5, 47, 44], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [4, 48, 41], ⟨469, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [68, 56, 67, 57, 17], ⟨15, true, (108579/1000000)⟩⟩, ⟨.polynomial 4, [69, 55, 66, 61, 14], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [52, 46, 51, 47, 8], ⟨126, true, (352/3125)⟩⟩, ⟨.polynomial 6, [52, 44, 50, 47, 9], ⟨269, true, (352/3125)⟩⟩, ⟨.polynomial 7, [74, 41, 72, 55, 14], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨269, true, (352/3125)⟩, ⟨126, true, (352/3125)⟩, ⟨36, true, (103239/1000000)⟩, ⟨15, true, (108579/1000000)⟩, ⟨469, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 44, 56, 45, 16], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 9, [54, 34, 53, 35, 13], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [76, 35, 63, 57, 22], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [6, 35, 68, 44, 10], ⟨16, true, (4341/40000)⟩⟩, ⟨.polynomial 12, [4, 40, 67, 48, 23], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [57, 35, 2, 40, 14], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [47, 69, 44, 10, 5, 71, 30], ⟨168, true, (117291/1000000)⟩⟩, ⟨.polynomial 15, [50, 66, 39, 7, 48, 70, 24], ⟨356, true, (175753/1000000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (175753/1000000)⟩, ⟨168, true, (117291/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨16, true, (4341/40000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩, ⟨138, true, (100951/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 7, 67, 53, 74, 49, 31], ⟨468, true, (14397/125000)⟩⟩, ⟨.polynomial 17, [74, 8, 68, 52, 72, 50, 32], ⟨568, true, (25263/125000)⟩⟩, ⟨.polynomial 18, [64, 50, 59, 55, 63, 51, 24], ⟨467, true, (14257/125000)⟩⟩, ⟨.polynomial 19, [60, 5, 37, 66, 12, 45, 17], ⟨279, true, (30451/250000)⟩⟩, ⟨.polynomial 20, [7, 72, 75, 51, 12, 41, 36], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 21, [68, 39, 7, 62, 10, 2, 23], ⟨167, true, (96653/1000000)⟩⟩, ⟨.polynomial 22, [69, 40, 48, 15, 67, 41, 19], ⟨127, true, (7311/50000)⟩⟩, ⟨.polynomial 23, [83, 74, 6], ⟨48, true, (37647/125000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (37647/125000)⟩, ⟨127, true, (7311/50000)⟩, ⟨167, true, (96653/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (30451/250000)⟩, ⟨467, true, (14257/125000)⟩, ⟨568, true, (25263/125000)⟩, ⟨468, true, (14397/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [34, 75, 6], ⟨56, false, (581391/1000000)⟩⟩, ⟨.polynomial 25, [13, 76, 10], ⟨18, true, (9963/31250)⟩⟩, ⟨.polynomial 26, [78, 77, 5], ⟨78, true, (140159/500000)⟩⟩, ⟨.polynomial 27, [73, 68, 8], ⟨247, true, (37507/125000)⟩⟩, ⟨.polynomial 28, [54, 9, 6], ⟨146, true, (303709/1000000)⟩⟩, ⟨.polynomial 29, [10, 19, 47], ⟨469, true, (62059/200000)⟩⟩, ⟨.polynomial 30, [53, 51, 8], ⟨156, true, (282653/1000000)⟩⟩, ⟨.polynomial 31, [51, 6], ⟨59, true, (60219/500000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (60219/500000)⟩, ⟨156, true, (282653/1000000)⟩, ⟨469, true, (62059/200000)⟩, ⟨146, true, (303709/1000000)⟩, ⟨247, true, (37507/125000)⟩, ⟨78, true, (140159/500000)⟩, ⟨18, true, (9963/31250)⟩, ⟨56, false, (581391/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 16, 89, 27, 8, 68, 60], ⟨468, true, (134743/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [46, 62, 89, 92, 50, 38], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [9, 55, 86, 90, 89, 16], ⟨578, true, (143341/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [45, 17, 86, 92, 100, 27], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [46, 1, 9, 92, 46], ⟨78, false, (320077/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 16, 88, 89, 104, 86, 85], ⟨236, true, (120021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [42, 9, 32, 84, 86, 74, 29], ⟨368, true, (93843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [43, 65, 16, 11, 47, 45], ⟨237, false, (294981/500000)⟩⟩]
def state4 : List Endpoint := [⟨237, false, (294981/500000)⟩, ⟨368, true, (93843/1000000)⟩, ⟨236, true, (120021/1000000)⟩, ⟨78, false, (320077/500000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (143341/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨468, true, (134743/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨237, false, (294981/500000)⟩, ⟨368, true, (93843/1000000)⟩, ⟨236, true, (120021/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨247, false, (597/1000)⟩, ⟨468, true, (134743/1000000)⟩, ⟨59, true, (60219/500000)⟩, ⟨156, true, (282653/1000000)⟩, ⟨469, true, (62059/200000)⟩, ⟨247, true, (37507/125000)⟩, ⟨18, true, (9963/31250)⟩, ⟨127, true, (7311/50000)⟩, ⟨167, true, (96653/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (30451/250000)⟩, ⟨467, true, (14257/125000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨278, false, (21293558803/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21, 26, 27, 29, 40, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 58, 60, 61, 62, 63, 66, 67, 68, 71, 72, 73, 75, 76, 77, 80, 81, 84, 86, 87, 88, 91, 93, 95, 97, 99, 100, 101, 105, 106, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [22, 38, 11, 9, 49, 16], ⟨479, true, (107089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [5, 16, 49, 51, 52, 12], ⟨126, true, (16361/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [6, 17, 50, 52, 51, 16], ⟨269, true, (25417/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [24, 11, 0, 53, 25, 19], ⟨146, false, (646041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [25, 12, 1, 54, 25], ⟨469, false, (65641/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [26, 4, 19, 14, 66, 64, 59], ⟨17, true, (118847/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [25, 19, 53, 54, 67, 0, 16], ⟨16, true, (127623/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 19, 22, 45, 46, 43, 41], ⟨579, true, (4791/40000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (4791/40000)⟩, ⟨16, true, (127623/1000000)⟩, ⟨17, true, (118847/1000000)⟩, ⟨469, false, (65641/100000)⟩, ⟨146, false, (646041/1000000)⟩, ⟨269, true, (25417/200000)⟩, ⟨126, true, (16361/125000)⟩, ⟨479, true, (107089/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 41, 7, 23, 67, 1, 62], ⟨17, true, (1/8)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 42, 8, 24, 60, 7, 27], ⟨127, true, (749/4000)⟩⟩, ⟨.polynomial 32, [13, 3, 53], ⟨13, true, (325199/1000000)⟩⟩, ⟨.polynomial 33, [68, 2, 49], ⟨14, true, (311/1000)⟩⟩, ⟨.polynomial 34, [70, 65, 17], ⟨48, true, (320743/1000000)⟩⟩, ⟨.polynomial 35, [15, 11, 56], ⟨123, true, (343909/1000000)⟩⟩, ⟨.polynomial 36, [36, 4, 52], ⟨247, false, (119249/200000)⟩⟩, ⟨.polynomial 37, [50, 7, 48], ⟨569, true, (12231/40000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (12231/40000)⟩, ⟨247, false, (119249/200000)⟩, ⟨123, true, (343909/1000000)⟩, ⟨48, true, (320743/1000000)⟩, ⟨14, true, (311/1000)⟩, ⟨13, true, (325199/1000000)⟩, ⟨127, true, (749/4000)⟩, ⟨17, true, (1/8)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 3, [76, 70, 5, 22, 46], ⟨15, true, (124441/1000000)⟩⟩, ⟨.polynomial 5, [68, 65, 67, 7, 2], ⟨126, true, (137453/1000000)⟩⟩, ⟨.polynomial 6, [68, 32, 67, 66, 3], ⟨269, true, (25449/200000)⟩⟩, ⟨.polynomial 7, [81, 36, 79, 71, 43], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 8, [6, 65, 72, 66, 45], ⟨138, true, (110097/1000000)⟩⟩, ⟨.polynomial 10, [82, 37, 75, 72, 50], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 12, [2, 62, 77, 67, 50], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 13, [72, 59, 1, 62, 43], ⟨149, true, (97791/1000000)⟩⟩]
def state7 : List Endpoint := [⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨138, true, (110097/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨269, true, (25449/200000)⟩, ⟨126, true, (137453/1000000)⟩, ⟨15, true, (124441/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [67, 79, 25, 7, 3, 80, 56], ⟨168, true, (24401/200000)⟩⟩, ⟨.polynomial 15, [69, 78, 32, 5, 68, 80, 51], ⟨356, true, (44111/250000)⟩⟩, ⟨.polynomial 17, [82, 5, 79, 70, 81, 69, 57], ⟨568, true, (205971/1000000)⟩⟩, ⟨.polynomial 18, [77, 69, 75, 73, 36, 70, 50], ⟨467, true, (117023/1000000)⟩⟩, ⟨.polynomial 19, [76, 4, 61, 79, 9, 66, 24], ⟨279, true, (66149/500000)⟩⟩, ⟨.polynomial 21, [80, 62, 5, 77, 7, 1, 50], ⟨167, true, (97067/1000000)⟩⟩, ⟨.polynomial 24, [57, 83, 3], ⟨56, false, (144381/250000)⟩⟩, ⟨.polynomial 38, [33, 13, 74], ⟨123, true, (175237/500000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (175237/500000)⟩, ⟨56, false, (144381/250000)⟩, ⟨167, true, (97067/1000000)⟩, ⟨279, true, (66149/500000)⟩, ⟨467, true, (117023/1000000)⟩, ⟨568, true, (205971/1000000)⟩, ⟨356, true, (44111/250000)⟩, ⟨168, true, (24401/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 27, [82, 80, 4], ⟨247, true, (303023/1000000)⟩⟩, ⟨.polynomial 28, [71, 5, 3], ⟨146, true, (30709/100000)⟩⟩, ⟨.polynomial 29, [6, 33, 67], ⟨469, true, (39639/125000)⟩⟩, ⟨.polynomial 30, [72, 70, 5], ⟨156, true, (283067/1000000)⟩⟩, ⟨.polynomial 31, [20, 5], ⟨59, true, (4161/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 11, 93, 40, 24, 82, 77], ⟨468, true, (69423/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [65, 11, 91, 94, 98, 18], ⟨36, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [65, 14, 92, 32, 101, 7, 91], ⟨236, true, (78/625)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (78/625)⟩, ⟨36, true, (52381/500000)⟩, ⟨468, true, (69423/500000)⟩, ⟨59, true, (4161/31250)⟩, ⟨156, true, (283067/1000000)⟩, ⟨469, true, (39639/125000)⟩, ⟨146, true, (30709/100000)⟩, ⟨247, true, (303023/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨236, true, (78/625)⟩, ⟨36, true, (52381/500000)⟩, ⟨468, true, (69423/500000)⟩, ⟨59, true, (4161/31250)⟩, ⟨156, true, (283067/1000000)⟩, ⟨469, true, (39639/125000)⟩, ⟨146, true, (30709/100000)⟩, ⟨247, true, (303023/1000000)⟩, ⟨167, true, (97067/1000000)⟩, ⟨279, true, (66149/500000)⟩, ⟨467, true, (117023/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨138, true, (110097/1000000)⟩, ⟨126, true, (137453/1000000)⟩, ⟨569, true, (12231/40000)⟩, ⟨247, false, (119249/200000)⟩, ⟨14, true, (311/1000)⟩, ⟨13, true, (325199/1000000)⟩, ⟨127, true, (749/4000)⟩, ⟨17, true, (1/8)⟩, ⟨237, false, (294981/500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 17, 18, 19, 22, 24, 25, 28, 29, 30, 31, 40, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [22, 42, 48, 0, 60, 19, 21], ⟨16, true, (34093/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [26, 7, 16, 51, 53, 47, 15], ⟨368, true, (47407/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [27, 41, 22, 9, 51, 13], ⟨479, true, (21489/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [20, 13, 51, 53, 52, 12], ⟨269, true, (64441/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [28, 9, 0, 54, 29, 15], ⟨146, false, (161059/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [29, 10, 1, 55, 29], ⟨469, false, (654613/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 14, 16, 45, 46, 43, 22], ⟨579, true, (24743/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 42, 4, 17, 25, 6, 61], ⟨17, true, (131089/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (131089/1000000)⟩, ⟨579, true, (24743/200000)⟩, ⟨469, false, (654613/1000000)⟩, ⟨146, false, (161059/250000)⟩, ⟨269, true, (64441/500000)⟩, ⟨479, true, (21489/200000)⟩, ⟨368, true, (47407/500000)⟩, ⟨16, true, (34093/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 43, 5, 18, 59, 23, 21], ⟨127, true, (188997/1000000)⟩⟩, ⟨.polynomial 32, [10, 8, 53], ⟨13, true, (167067/500000)⟩⟩, ⟨.polynomial 33, [67, 2, 49], ⟨14, true, (317089/1000000)⟩⟩, ⟨.polynomial 34, [69, 64, 13], ⟨48, true, (162423/500000)⟩⟩, ⟨.polynomial 35, [12, 27, 56], ⟨123, true, (355253/1000000)⟩⟩, ⟨.polynomial 36, [38, 4, 52], ⟨247, false, (297249/500000)⟩⟩, ⟨.polynomial 37, [50, 7, 49], ⟨569, true, (61943/200000)⟩⟩, ⟨.polynomial 3, [74, 69, 5, 18, 47], ⟨15, true, (13083/100000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (13083/100000)⟩, ⟨569, true, (61943/200000)⟩, ⟨247, false, (297249/500000)⟩, ⟨123, true, (355253/1000000)⟩, ⟨48, true, (162423/500000)⟩, ⟨14, true, (317089/1000000)⟩, ⟨13, true, (167067/500000)⟩, ⟨127, true, (188997/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 5, [67, 64, 66, 7, 2], ⟨126, true, (138131/1000000)⟩⟩, ⟨.polynomial 6, [67, 26, 66, 65, 3], ⟨269, true, (129261/1000000)⟩⟩, ⟨.polynomial 7, [79, 30, 77, 70, 45], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 8, [6, 65, 71, 66, 47], ⟨138, true, (6981/62500)⟩⟩, ⟨.polynomial 10, [80, 31, 74, 71, 51], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 13, [70, 58, 0, 61, 44], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 14, [66, 77, 20, 6, 2, 78, 56], ⟨168, true, (123343/1000000)⟩⟩, ⟨.polynomial 15, [68, 76, 27, 4, 67, 78, 52], ⟨356, true, (176501/1000000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (176501/1000000)⟩, ⟨168, true, (123343/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨138, true, (6981/62500)⟩, ⟨38, true, (1528/15625)⟩, ⟨269, true, (129261/1000000)⟩, ⟨126, true, (138131/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [80, 4, 77, 69, 79, 68, 57], ⟨568, true, (206647/1000000)⟩⟩, ⟨.polynomial 18, [75, 68, 73, 72, 32, 69, 51], ⟨467, true, (117441/1000000)⟩⟩, ⟨.polynomial 19, [74, 4, 61, 77, 8, 65, 21], ⟨279, true, (831/6250)⟩⟩, ⟨.polynomial 21, [78, 62, 5, 75, 6, 1, 51], ⟨167, true, (19423/200000)⟩⟩, ⟨.polynomial 24, [58, 81, 3], ⟨56, false, (36053/62500)⟩⟩, ⟨.polynomial 38, [29, 12, 73], ⟨123, true, (355931/1000000)⟩⟩, ⟨.polynomial 27, [80, 78, 4], ⟨247, true, (303441/1000000)⟩⟩, ⟨.polynomial 28, [70, 5, 3], ⟨146, true, (76889/250000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (76889/250000)⟩, ⟨247, true, (303441/1000000)⟩, ⟨123, true, (355931/1000000)⟩, ⟨56, false, (36053/62500)⟩, ⟨167, true, (19423/200000)⟩, ⟨279, true, (831/6250)⟩, ⟨467, true, (117441/1000000)⟩, ⟨568, true, (206647/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨146, true, (76889/250000)⟩, ⟨247, true, (303441/1000000)⟩, ⟨123, true, (355931/1000000)⟩, ⟨56, false, (36053/62500)⟩, ⟨167, true, (19423/200000)⟩, ⟨279, true, (831/6250)⟩, ⟨467, true, (117441/1000000)⟩, ⟨568, true, (206647/1000000)⟩, ⟨356, true, (176501/1000000)⟩, ⟨168, true, (123343/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨138, true, (6981/62500)⟩, ⟨38, true, (1528/15625)⟩, ⟨126, true, (138131/1000000)⟩, ⟨569, true, (61943/200000)⟩, ⟨247, false, (297249/500000)⟩, ⟨48, true, (162423/500000)⟩, ⟨14, true, (317089/1000000)⟩, ⟨13, true, (167067/500000)⟩, ⟨127, true, (188997/1000000)⟩, ⟨17, true, (131089/1000000)⟩, ⟨479, true, (21489/200000)⟩, ⟨16, true, (34093/250000)⟩, ⟨36, true, (52381/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 24, 29, 31, 33, 54, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [6, 22, 35], ⟨469, true, (158943/500000)⟩⟩, ⟨.polynomial 30, [39, 37, 5], ⟨156, true, (56623/200000)⟩⟩, ⟨.polynomial 31, [17, 5], ⟨59, true, (135073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [37, 11, 59, 27, 20, 49, 44], ⟨468, true, (139687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [35, 11, 57, 60, 63, 17], ⟨36, true, (20953/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [35, 14, 58, 28, 66, 7, 57], ⟨236, true, (62737/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [31, 48, 54, 0, 66, 25, 27], ⟨16, true, (17389/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [34, 7, 21, 57, 59, 53, 19], ⟨368, true, (94983/1000000)⟩⟩]
def state14 : List Endpoint := [⟨368, true, (94983/1000000)⟩, ⟨16, true, (17389/125000)⟩, ⟨236, true, (62737/500000)⟩, ⟨36, true, (20953/200000)⟩, ⟨468, true, (139687/1000000)⟩, ⟨59, true, (135073/1000000)⟩, ⟨156, true, (56623/200000)⟩, ⟨469, true, (158943/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [35, 47, 28, 9, 57, 18], ⟨479, true, (26873/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [25, 15, 57, 59, 58, 14], ⟨269, true, (25873/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [36, 9, 0, 60, 37, 20], ⟨146, false, (643753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [37, 10, 1, 61, 37], ⟨469, false, (65413/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 16, 18, 51, 52, 49, 27], ⟨579, true, (124307/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 48, 4, 19, 31, 6, 67], ⟨17, true, (132437/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 49, 5, 20, 65, 28, 25], ⟨127, true, (37837/200000)⟩⟩, ⟨.polynomial 32, [10, 8, 59], ⟨13, true, (336877/1000000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (336877/1000000)⟩, ⟨127, true, (37837/200000)⟩, ⟨17, true, (132437/1000000)⟩, ⟨579, true, (124307/1000000)⟩, ⟨469, false, (65413/100000)⟩, ⟨146, false, (643753/1000000)⟩, ⟨269, true, (25873/200000)⟩, ⟨479, true, (26873/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [73, 2, 55], ⟨14, true, (318437/1000000)⟩⟩, ⟨.polynomial 34, [75, 70, 13], ⟨48, true, (325687/1000000)⟩⟩, ⟨.polynomial 35, [12, 32, 62], ⟨123, true, (71321/200000)⟩⟩, ⟨.polynomial 36, [46, 4, 58], ⟨247, false, (59431/100000)⟩⟩, ⟨.polynomial 37, [56, 7, 55], ⟨569, true, (310307/1000000)⟩⟩, ⟨.polynomial 3, [80, 75, 5, 18, 53], ⟨15, true, (26409/200000)⟩⟩, ⟨.polynomial 5, [73, 70, 72, 7, 2], ⟨126, true, (34551/250000)⟩⟩, ⟨.polynomial 6, [73, 28, 72, 71, 3], ⟨269, true, (64703/500000)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (64703/500000)⟩, ⟨126, true, (34551/250000)⟩, ⟨15, true, (26409/200000)⟩, ⟨569, true, (310307/1000000)⟩, ⟨247, false, (59431/100000)⟩, ⟨123, true, (71321/200000)⟩, ⟨48, true, (325687/1000000)⟩, ⟨14, true, (318437/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 8, [5, 70, 76, 71, 53], ⟨138, true, (55943/500000)⟩⟩, ⟨.polynomial 14, [69, 80, 17, 3, 0, 81, 59], ⟨168, true, (3089/25000)⟩⟩, ⟨.polynomial 15, [71, 79, 24, 39, 70, 81, 56], ⟨356, true, (176507/1000000)⟩⟩, ⟨.polynomial 17, [83, 2, 80, 72, 82, 71, 60], ⟨568, true, (206727/1000000)⟩⟩, ⟨.polynomial 18, [78, 71, 76, 75, 29, 72, 56], ⟨467, true, (47/400)⟩⟩, ⟨.polynomial 19, [77, 39, 64, 80, 5, 68, 18], ⟨279, true, (133081/1000000)⟩⟩, ⟨.polynomial 21, [81, 65, 40, 78, 41, 1, 56], ⟨167, true, (48561/500000)⟩⟩, ⟨.polynomial 24, [62, 84, 3], ⟨56, false, (9012/15625)⟩⟩]
def state17 : List Endpoint := [⟨56, false, (9012/15625)⟩, ⟨167, true, (48561/500000)⟩, ⟨279, true, (133081/1000000)⟩, ⟨467, true, (47/400)⟩, ⟨568, true, (206727/1000000)⟩, ⟨356, true, (176507/1000000)⟩, ⟨168, true, (3089/25000)⟩, ⟨138, true, (55943/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨56, false, (9012/15625)⟩, ⟨167, true, (48561/500000)⟩, ⟨279, true, (133081/1000000)⟩, ⟨467, true, (47/400)⟩, ⟨356, true, (176507/1000000)⟩, ⟨168, true, (3089/25000)⟩, ⟨138, true, (55943/500000)⟩, ⟨126, true, (34551/250000)⟩, ⟨569, true, (310307/1000000)⟩, ⟨247, false, (59431/100000)⟩, ⟨48, true, (325687/1000000)⟩, ⟨14, true, (318437/1000000)⟩, ⟨13, true, (336877/1000000)⟩, ⟨127, true, (37837/200000)⟩, ⟨17, true, (132437/1000000)⟩, ⟨479, true, (26873/250000)⟩, ⟨16, true, (17389/125000)⟩, ⟨236, true, (62737/500000)⟩, ⟨36, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 9, 11, 12, 14, 15, 16, 17, 18, 23, 25, 26, 27, 42, 43, 45, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [17, 7, 41], ⟨123, true, (178339/500000)⟩⟩, ⟨.polynomial 27, [48, 46, 4], ⟨247, true, (607/2000)⟩⟩, ⟨.polynomial 28, [38, 5, 3], ⟨146, true, (153811/500000)⟩⟩, ⟨.polynomial 29, [6, 18, 35], ⟨469, true, (39749/125000)⟩⟩, ⟨.polynomial 30, [39, 37, 5], ⟨156, true, (141561/500000)⟩⟩, ⟨.polynomial 31, [13, 5], ⟨59, true, (27071/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [37, 10, 59, 24, 16, 49, 44], ⟨468, true, (69929/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 12, 57, 23, 65, 6, 56], ⟨236, true, (62783/500000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (62783/500000)⟩, ⟨468, true, (69929/500000)⟩, ⟨59, true, (27071/200000)⟩, ⟨156, true, (141561/500000)⟩, ⟨469, true, (39749/125000)⟩, ⟨146, true, (153811/500000)⟩, ⟨247, true, (607/2000)⟩, ⟨123, true, (178339/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [30, 47, 53, 0, 65, 20, 22], ⟨16, true, (139837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [33, 6, 16, 56, 58, 52, 15], ⟨368, true, (95003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [34, 46, 23, 8, 56, 29], ⟨479, true, (53749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [20, 14, 56, 58, 57, 13], ⟨269, true, (8089/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [35, 8, 0, 59, 36, 31], ⟨146, false, (321847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [36, 9, 1, 60, 36], ⟨469, false, (654071/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 15, 17, 50, 51, 48, 22], ⟨579, true, (31099/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 47, 4, 18, 26, 6, 66], ⟨17, true, (132751/1000000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (132751/1000000)⟩, ⟨579, true, (31099/250000)⟩, ⟨469, false, (654071/1000000)⟩, ⟨146, false, (321847/500000)⟩, ⟨269, true, (8089/62500)⟩, ⟨479, true, (53749/500000)⟩, ⟨368, true, (95003/1000000)⟩, ⟨16, true, (139837/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 48, 5, 19, 64, 23, 36], ⟨127, true, (94603/500000)⟩⟩, ⟨.polynomial 32, [35, 8, 58], ⟨13, true, (168801/500000)⟩⟩, ⟨.polynomial 33, [72, 2, 54], ⟨14, true, (318751/1000000)⟩⟩, ⟨.polynomial 34, [74, 69, 12], ⟨48, true, (162929/500000)⟩⟩, ⟨.polynomial 35, [12, 27, 61], ⟨123, true, (35677/100000)⟩⟩, ⟨.polynomial 36, [45, 4, 57], ⟨247, false, (594289/1000000)⟩⟩, ⟨.polynomial 37, [55, 7, 54], ⟨569, true, (77599/250000)⟩⟩, ⟨.polynomial 3, [79, 74, 5, 17, 52], ⟨15, true, (132277/1000000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (132277/1000000)⟩, ⟨569, true, (77599/250000)⟩, ⟨247, false, (594289/1000000)⟩, ⟨123, true, (35677/100000)⟩, ⟨48, true, (162929/500000)⟩, ⟨14, true, (318751/1000000)⟩, ⟨13, true, (168801/500000)⟩, ⟨127, true, (94603/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 5, [72, 69, 71, 7, 2], ⟨126, true, (34553/250000)⟩⟩, ⟨.polynomial 6, [72, 27, 71, 70, 3], ⟨269, true, (129429/1000000)⟩⟩, ⟨.polynomial 8, [5, 69, 75, 70, 52], ⟨138, true, (11191/100000)⟩⟩, ⟨.polynomial 14, [68, 79, 17, 3, 0, 80, 58], ⟨168, true, (30899/250000)⟩⟩, ⟨.polynomial 15, [70, 78, 23, 49, 69, 80, 55], ⟨356, true, (44127/250000)⟩⟩, ⟨.polynomial 17, [82, 2, 79, 71, 81, 70, 59], ⟨568, true, (206737/1000000)⟩⟩, ⟨.polynomial 18, [77, 70, 75, 74, 28, 71, 55], ⟨467, true, (29377/250000)⟩⟩, ⟨.polynomial 19, [76, 50, 63, 79, 5, 67, 18], ⟨279, true, (16637/125000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (16637/125000)⟩, ⟨467, true, (29377/250000)⟩, ⟨568, true, (206737/1000000)⟩, ⟨356, true, (44127/250000)⟩, ⟨168, true, (30899/250000)⟩, ⟨138, true, (11191/100000)⟩, ⟨269, true, (129429/1000000)⟩, ⟨126, true, (34553/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (16637/125000)⟩, ⟨467, true, (29377/250000)⟩, ⟨568, true, (206737/1000000)⟩, ⟨356, true, (44127/250000)⟩, ⟨168, true, (30899/250000)⟩, ⟨138, true, (11191/100000)⟩, ⟨126, true, (34553/250000)⟩, ⟨569, true, (77599/250000)⟩, ⟨247, false, (594289/1000000)⟩, ⟨48, true, (162929/500000)⟩, ⟨14, true, (318751/1000000)⟩, ⟨13, true, (168801/500000)⟩, ⟨127, true, (94603/500000)⟩, ⟨17, true, (132751/1000000)⟩, ⟨479, true, (53749/500000)⟩, ⟨16, true, (139837/1000000)⟩, ⟨236, true, (62783/500000)⟩, ⟨36, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 16, 21, 23, 24, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 21, [44, 30, 18, 41, 19, 1, 22], ⟨167, true, (97123/1000000)⟩⟩, ⟨.polynomial 24, [28, 47, 3], ⟨56, false, (288379/500000)⟩⟩, ⟨.polynomial 38, [18, 8, 40], ⟨123, true, (178389/500000)⟩⟩, ⟨.polynomial 27, [46, 44, 4], ⟨247, true, (75877/250000)⟩⟩, ⟨.polynomial 28, [37, 5, 3], ⟨146, true, (307631/1000000)⟩⟩, ⟨.polynomial 29, [6, 19, 35], ⟨469, true, (159003/500000)⟩⟩, ⟨.polynomial 31, [13, 4], ⟨59, true, (135397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [36, 10, 56, 24, 16, 46, 42], ⟨468, true, (34973/250000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (34973/250000)⟩, ⟨59, true, (135397/1000000)⟩, ⟨469, true, (159003/500000)⟩, ⟨146, true, (307631/1000000)⟩, ⟨247, true, (75877/250000)⟩, ⟨123, true, (178389/500000)⟩, ⟨56, false, (288379/500000)⟩, ⟨167, true, (97123/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 12, 54, 23, 62, 5, 53], ⟨236, true, (62789/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [30, 45, 50, 0, 62, 20, 22], ⟨16, true, (140019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [33, 5, 16, 53, 55, 49, 15], ⟨368, true, (47503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [34, 44, 23, 7, 53, 29], ⟨479, true, (107499/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [20, 13, 53, 55, 54, 12], ⟨269, true, (129431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [35, 7, 0, 56, 36, 31], ⟨146, false, (643687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [36, 8, 1, 57, 36], ⟨469, false, (40879/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 14, 16, 48, 49, 47, 22], ⟨579, true, (124409/1000000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (124409/1000000)⟩, ⟨469, false, (40879/62500)⟩, ⟨146, false, (643687/1000000)⟩, ⟨269, true, (129431/1000000)⟩, ⟨479, true, (107499/1000000)⟩, ⟨368, true, (47503/500000)⟩, ⟨16, true, (140019/1000000)⟩, ⟨236, true, (62789/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 46, 4, 17, 26, 6, 63], ⟨17, true, (66413/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 47, 5, 18, 61, 23, 36], ⟨127, true, (23651/125000)⟩⟩, ⟨.polynomial 32, [35, 8, 56], ⟨13, true, (42223/125000)⟩⟩, ⟨.polynomial 33, [69, 2, 52], ⟨14, true, (159413/500000)⟩⟩, ⟨.polynomial 34, [71, 66, 12], ⟨48, true, (81473/250000)⟩⟩, ⟨.polynomial 35, [12, 27, 59], ⟨123, true, (35679/100000)⟩⟩, ⟨.polynomial 36, [45, 4, 55], ⟨247, false, (594287/1000000)⟩⟩, ⟨.polynomial 37, [54, 7, 53], ⟨569, true, (310409/1000000)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (310409/1000000)⟩, ⟨247, false, (594287/1000000)⟩, ⟨123, true, (35679/100000)⟩, ⟨48, true, (81473/250000)⟩, ⟨14, true, (159413/500000)⟩, ⟨13, true, (42223/125000)⟩, ⟨127, true, (23651/125000)⟩, ⟨17, true, (66413/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 3, [76, 71, 5, 17, 52], ⟨15, true, (132323/1000000)⟩⟩, ⟨.polynomial 5, [69, 66, 68, 7, 2], ⟨126, true, (138213/1000000)⟩⟩, ⟨.polynomial 6, [69, 26, 68, 67, 3], ⟨269, true, (16179/125000)⟩⟩, ⟨.polynomial 8, [5, 66, 72, 67, 52], ⟨138, true, (13989/125000)⟩⟩, ⟨.polynomial 14, [66, 76, 17, 3, 0, 77, 57], ⟨168, true, (61801/500000)⟩⟩, ⟨.polynomial 39, [69, 75, 24, 49, 67, 8, 55], ⟨346, true, (134227/1000000)⟩⟩, ⟨.polynomial 18, [73, 67, 71, 70, 26, 68, 54], ⟨467, true, (117509/1000000)⟩⟩, ⟨.polynomial 40, [49, 22, 50, 1, 73, 69, 54], ⟨369, true, (102623/1000000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (102623/1000000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨346, true, (134227/1000000)⟩, ⟨168, true, (61801/500000)⟩, ⟨138, true, (13989/125000)⟩, ⟨269, true, (16179/125000)⟩, ⟨126, true, (138213/1000000)⟩, ⟨15, true, (132323/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨369, true, (102623/1000000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨168, true, (61801/500000)⟩, ⟨269, true, (16179/125000)⟩, ⟨126, true, (138213/1000000)⟩, ⟨569, true, (310409/1000000)⟩, ⟨48, true, (81473/250000)⟩, ⟨14, true, (159413/500000)⟩, ⟨13, true, (42223/125000)⟩, ⟨17, true, (66413/500000)⟩, ⟨146, false, (643687/1000000)⟩, ⟨479, true, (107499/1000000)⟩, ⟨16, true, (140019/1000000)⟩, ⟨236, true, (62789/500000)⟩, ⟨167, true, (97123/1000000)⟩, ⟨356, true, (44127/250000)⟩, ⟨36, true, (20953/200000)⟩, ⟨149, true, (1528/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 3, 5, 6, 8, 11, 12, 13, 15, 18, 20, 22, 23, 31, 35, 49, 50, 53, 54, 55, 58, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [32, 17, 23, 35, 3, 26, 10], ⟨279, true, (66549/500000)⟩⟩, ⟨.polynomial 38, [14, 5, 31], ⟨123, true, (356791/1000000)⟩⟩, ⟨.polynomial 41, [36, 21, 5], ⟨469, false, (654063/1000000)⟩⟩, ⟨.polynomial 29, [4, 14, 26], ⟨469, true, (39751/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [26, 19, 44, 20, 10, 35, 32], ⟨468, true, (139899/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [26, 7, 42, 17, 49, 3, 41], ⟨236, true, (6279/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [24, 35, 38, 0, 49, 14, 15], ⟨16, true, (4377/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [26, 3, 10, 41, 27, 24], ⟨146, false, (321843/500000)⟩⟩]
def state26 : List Endpoint := [⟨146, false, (321843/500000)⟩, ⟨16, true, (4377/31250)⟩, ⟨236, true, (6279/50000)⟩, ⟨468, true, (139899/1000000)⟩, ⟨469, true, (39751/125000)⟩, ⟨469, false, (654063/1000000)⟩, ⟨123, true, (356791/1000000)⟩, ⟨279, true, (66549/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 22, 9, 34, 35, 33, 13], ⟨579, true, (124411/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 32, 20, 10, 16, 2, 47], ⟨17, true, (26569/200000)⟩⟩, ⟨.polynomial 32, [26, 3, 40], ⟨13, true, (337829/1000000)⟩⟩, ⟨.polynomial 33, [52, 1, 37], ⟨14, true, (63769/200000)⟩⟩, ⟨.polynomial 34, [54, 49, 7], ⟨48, true, (325899/1000000)⟩⟩, ⟨.polynomial 35, [7, 17, 43], ⟨123, true, (356793/1000000)⟩⟩, ⟨.polynomial 42, [8, 46, 43], ⟨237, true, (15579/50000)⟩⟩, ⟨.polynomial 43, [9, 18, 15], ⟨239, true, (71527/200000)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (71527/200000)⟩, ⟨237, true, (15579/50000)⟩, ⟨123, true, (356793/1000000)⟩, ⟨48, true, (325899/1000000)⟩, ⟨14, true, (63769/200000)⟩, ⟨13, true, (337829/1000000)⟩, ⟨17, true, (26569/200000)⟩, ⟨579, true, (124411/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [40, 7, 39], ⟨569, true, (310411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [39, 32, 57, 33, 4, 48, 45], ⟨468, true, (139901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [36, 47, 50, 12, 61, 7, 8], ⟨16, true, (5603/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [16, 42, 30, 20, 7, 0, 57], ⟨17, true, (132849/1000000)⟩⟩, ⟨.polynomial 32, [36, 1, 50], ⟨13, true, (4223/12500)⟩⟩, ⟨.polynomial 34, [63, 58, 3], ⟨48, true, (325901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [40, 51, 54, 16, 65, 1, 2], ⟨16, true, (70039/500000)⟩⟩, ⟨.polynomial 32, [39, 0, 53], ⟨13, true, (337843/1000000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (337843/1000000)⟩, ⟨16, true, (70039/500000)⟩, ⟨48, true, (325901/1000000)⟩, ⟨13, true, (4223/12500)⟩, ⟨17, true, (132849/1000000)⟩, ⟨16, true, (5603/40000)⟩, ⟨468, true, (139901/1000000)⟩, ⟨569, true, (310411/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-337843/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-325901/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-71527/200000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-356793/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-6279/50000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-310411/1000000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-15579/50000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-66549/500000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (337843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((337843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (325901/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((325901/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨239, true, (71527/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((71527/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (356793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((356793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (6279/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((6279/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (310411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((310411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨237, true, (15579/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((15579/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (66549/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((66549/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(245523/500000)), ((31/251),(234713/500000)), ((265287/500000),(220/251)), ((217027/500000),(220/251)), ((251187/500000),(220/251)), ((266269/500000),(220/251)), ((35111/125000),(110777/200000)), ((43301/200000),(491407/1000000)), ((131747/500000),(83581/125000)), ((115879/250000),(156699/200000)), ((365311/500000),1), ((31/251),(505947/1000000)), ((31/251),(480307/1000000)), ((368283/500000),1)]

def box0 : Box := [((31/251),(245523/500000)), ((31/251),(234713/500000)), ((265287/500000),(220/251)), ((86347/200000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((255929/1000000),(161721/250000)), ((31/251),(514461/1000000)), ((105287/500000),(713673/1000000)), ((370523/1000000),(156699/200000)), ((365311/500000),1), ((31/251),(275297/500000)), ((31/251),(527469/1000000)), ((368283/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(245523/500000)⟩, ⟨1,3,true,(86347/200000)⟩, ⟨1,11,false,(275297/500000)⟩, ⟨2,10,true,(365311/500000)⟩, ⟨3,1,false,(25943/50000)⟩, ⟨4,1,false,(234713/500000)⟩, ⟨4,2,true,(265287/500000)⟩, ⟨5,13,true,(368283/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(245523/500000)), ((31/251),(234713/500000)), ((265287/500000),(220/251)), ((86347/200000),(220/251)), ((42631/100000),(220/251)), ((266269/500000),(220/251)), ((54107/200000),(120723/200000)), ((6671/40000),(514461/1000000)), ((256603/1000000),(713673/1000000)), ((413791/1000000),(156699/200000)), ((365311/500000),1), ((31/251),(275297/500000)), ((31/251),(503953/1000000)), ((368283/500000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(266269/500000)⟩, ⟨7,7,true,(6671/40000)⟩, ⟨8,4,true,(42631/100000)⟩, ⟨8,12,false,(503953/1000000)⟩, ⟨9,6,false,(120723/200000)⟩, ⟨10,9,true,(413791/1000000)⟩, ⟨11,8,true,(256603/1000000)⟩, ⟨12,6,true,(54107/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(245523/500000)), ((31/251),(234713/500000)), ((265287/500000),(220/251)), ((217027/500000),(220/251)), ((477183/1000000),(220/251)), ((266269/500000),(220/251)), ((54107/200000),(120723/200000)), ((43301/200000),(514461/1000000)), ((256603/1000000),(27759/40000)), ((115879/250000),(156699/200000)), ((365311/500000),1), ((31/251),(273103/500000)), ((31/251),(480307/1000000)), ((368283/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(27759/40000)⟩, ⟨14,7,true,(43301/200000)⟩, ⟨15,9,true,(115879/250000)⟩, ⟨16,4,true,(86347/200000)⟩, ⟨1,3,true,(217027/500000)⟩, ⟨2,11,false,(273103/500000)⟩, ⟨8,4,true,(477183/1000000)⟩, ⟨8,12,false,(480307/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(245523/500000)), ((31/251),(234713/500000)), ((265287/500000),(220/251)), ((217027/500000),(220/251)), ((251187/500000),(220/251)), ((266269/500000),(220/251)), ((278983/1000000),(110777/200000)), ((43301/200000),(491407/1000000)), ((131747/500000),(83581/125000)), ((115879/250000),(156699/200000)), ((365311/500000),1), ((31/251),(505947/1000000)), ((31/251),(480307/1000000)), ((368283/500000),1)]
def cutGroup3 : List Cut := [⟨9,6,false,(110777/200000)⟩, ⟨9,7,false,(99971/200000)⟩, ⟨12,6,true,(278983/1000000)⟩, ⟨13,8,false,(83581/125000)⟩, ⟨17,8,true,(131747/500000)⟩, ⟨2,11,false,(505947/1000000)⟩, ⟨8,4,true,(251187/500000)⟩, ⟨9,7,false,(491407/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨12,6,true,(35111/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  exact coordinate_bounds p hbox hs hstate28


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6604926588931/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1130562506591/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4686690481/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((56342363/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1163645239477/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((4332527126847/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-87771866331/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((670890517/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-265701004511/3137500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2263816926847/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨469, false, (10510001093/15750250000)⟩, ⟨146, false, (33131449/50200000)⟩, ⟨139, false, (83521427010333/125500000000000)⟩, ⟨278, false, (21087673543/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (39279386801581/62750000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115641855879/25100000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (42167079085351/62750000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (63485037/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56000279/125500000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (10510001093/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((10510001093/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (83521427010333/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((83521427010333/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (21087673543/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((21087673543/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,7) true (39279386801581/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((39279386801581/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,5,6) false (13115641855879/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((13115641855879/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,2,4) true (42167079085351/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((42167079085351/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (63485037/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-63485037/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (56000279/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-56000279/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 62, 56], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [65, 52, 62, 57, 14], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [50, 45, 49, 46, 8], ⟨126, true, (29231/250000)⟩⟩, ⟨.polynomial 3, [50, 44, 48, 46, 9], ⟨269, true, (29231/250000)⟩⟩, ⟨.polynomial 4, [70, 41, 68, 53, 14], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [69, 41, 3, 43, 23], ⟨356, true, (176921/1000000)⟩⟩, ⟨.polynomial 6, [44, 39, 43, 42, 5], ⟨138, true, (55197/500000)⟩⟩, ⟨.polynomial 7, [53, 35, 52, 36, 14], ⟨479, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨479, true, (103239/1000000)⟩, ⟨138, true, (55197/500000)⟩, ⟨356, true, (176921/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (29231/250000)⟩, ⟨126, true, (29231/250000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 32, 63, 2, 22], ⟨357, true, (31001/200000)⟩⟩, ⟨.polynomial 9, [74, 37, 62, 57, 25], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [73, 35, 63, 48, 12], ⟨15, true, (109677/1000000)⟩⟩, ⟨.polynomial 11, [9, 38, 67, 47, 10], ⟨16, true, (4341/40000)⟩⟩, ⟨.polynomial 12, [7, 43, 66, 51, 27], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [58, 38, 3, 43, 17], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [50, 68, 47, 3, 7, 70, 33], ⟨168, true, (120413/1000000)⟩⟩, ⟨.polynomial 15, [53, 66, 42, 10, 51, 69, 27], ⟨356, true, (92103/500000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (92103/500000)⟩, ⟨168, true, (120413/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨16, true, (4341/40000)⟩, ⟨15, true, (109677/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (31001/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 9, 67, 56, 73, 52, 34], ⟨468, true, (117747/1000000)⟩⟩, ⟨.polynomial 17, [73, 10, 68, 55, 71, 53, 35], ⟨568, true, (10787/50000)⟩⟩, ⟨.polynomial 18, [65, 53, 61, 58, 64, 54, 27], ⟨467, true, (3603/31250)⟩⟩, ⟨.polynomial 19, [62, 5, 40, 67, 15, 48, 20], ⟨279, true, (64019/500000)⟩⟩, ⟨.polynomial 20, [7, 72, 74, 54, 15, 44, 39], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 21, [69, 42, 7, 64, 11, 2, 26], ⟨167, true, (9679/100000)⟩⟩, ⟨.polynomial 22, [70, 43, 51, 18, 68, 44, 22], ⟨127, true, (75951/500000)⟩⟩, ⟨.polynomial 23, [21, 75, 57], ⟨37, true, (289239/1000000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (289239/1000000)⟩, ⟨127, true, (75951/500000)⟩, ⟨167, true, (9679/100000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (64019/500000)⟩, ⟨467, true, (3603/31250)⟩, ⟨568, true, (10787/50000)⟩, ⟨468, true, (117747/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [83, 75, 7], ⟨48, true, (303747/1000000)⟩⟩, ⟨.polynomial 25, [13, 76, 10], ⟨18, true, (160969/500000)⟩⟩, ⟨.polynomial 26, [73, 69, 7], ⟨247, true, (18831/62500)⟩⟩, ⟨.polynomial 27, [56, 8, 5], ⟨146, true, (152543/500000)⟩⟩, ⟨.polynomial 28, [9, 20, 49], ⟨469, true, (62307/200000)⟩⟩, ⟨.polynomial 29, [55, 53, 7], ⟨156, true, (28279/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 14, 86, 28, 5, 69, 61], ⟨468, true, (137291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [50, 22, 86, 7, 26, 44], ⟨78, false, (9659/15625)⟩⟩]
def state3 : List Endpoint := [⟨78, false, (9659/15625)⟩, ⟨468, true, (137291/1000000)⟩, ⟨156, true, (28279/100000)⟩, ⟨469, true, (62307/200000)⟩, ⟨146, true, (152543/500000)⟩, ⟨247, true, (18831/62500)⟩, ⟨18, true, (160969/500000)⟩, ⟨48, true, (303747/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [49, 64, 87, 90, 52, 40], ⟨247, false, (148643/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [47, 57, 85, 88, 97, 17], ⟨357, true, (156301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [47, 16, 85, 90, 98, 29], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [48, 17, 86, 91, 54, 22], ⟨356, false, (473389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 15, 87, 88, 102, 86, 85], ⟨236, true, (60491/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [44, 9, 34, 84, 86, 76, 30], ⟨368, true, (18969/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [45, 67, 15, 11, 49, 47], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [46, 68, 16, 12, 84, 25], ⟨479, true, (107227/1000000)⟩⟩]
def state4 : List Endpoint := [⟨479, true, (107227/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (18969/200000)⟩, ⟨236, true, (60491/500000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (156301/1000000)⟩, ⟨247, false, (148643/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨479, true, (107227/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (18969/200000)⟩, ⟨236, true, (60491/500000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (156301/1000000)⟩, ⟨247, false, (148643/250000)⟩, ⟨468, true, (137291/1000000)⟩, ⟨156, true, (28279/100000)⟩, ⟨469, true, (62307/200000)⟩, ⟨247, true, (18831/62500)⟩, ⟨18, true, (160969/500000)⟩, ⟨127, true, (75951/500000)⟩, ⟨167, true, (9679/100000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (64019/500000)⟩, ⟨467, true, (3603/31250)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨278, false, (21087673543/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115641855879/25100000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63485037/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56000279/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 26, 27, 30, 43, 44, 45, 47, 49, 50, 52, 53, 54, 55, 56, 58, 59, 61, 63, 64, 65, 66, 69, 70, 71, 74, 75, 76, 78, 79, 80, 82, 83, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 104, 105, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [7, 17, 49, 51, 52, 13], ⟨126, true, (132311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [8, 18, 50, 52, 51, 17], ⟨269, true, (128579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [25, 12, 0, 53, 26, 20], ⟨146, false, (644547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [26, 13, 1, 54, 26], ⟨469, false, (163729/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [27, 4, 20, 15, 68, 66, 60], ⟨17, true, (12017/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [26, 20, 53, 54, 69, 0, 17], ⟨16, true, (128579/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 20, 23, 45, 46, 43, 41], ⟨579, true, (119837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 41, 7, 24, 69, 1, 63], ⟨17, true, (125237/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (125237/1000000)⟩, ⟨579, true, (119837/1000000)⟩, ⟨16, true, (128579/1000000)⟩, ⟨17, true, (12017/100000)⟩, ⟨469, false, (163729/250000)⟩, ⟨146, false, (644547/1000000)⟩, ⟨269, true, (128579/1000000)⟩, ⟨126, true, (132311/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 42, 8, 25, 60, 7, 28], ⟨127, true, (37539/200000)⟩⟩, ⟨.polynomial 30, [14, 3, 53], ⟨13, true, (65231/200000)⟩⟩, ⟨.polynomial 31, [15, 65, 52], ⟨37, true, (18161/62500)⟩⟩, ⟨.polynomial 32, [71, 3, 50], ⟨14, true, (311237/1000000)⟩⟩, ⟨.polynomial 33, [73, 66, 20], ⟨48, true, (323291/1000000)⟩⟩, ⟨.polynomial 34, [16, 62, 55], ⟨237, true, (153491/500000)⟩⟩, ⟨.polynomial 35, [50, 7, 48], ⟨569, true, (305837/1000000)⟩⟩, ⟨.polynomial 2, [67, 64, 66, 6, 22], ⟨126, true, (13791/100000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (13791/100000)⟩, ⟨569, true, (305837/1000000)⟩, ⟨237, true, (153491/500000)⟩, ⟨48, true, (323291/1000000)⟩, ⟨14, true, (311237/1000000)⟩, ⟨37, true, (18161/62500)⟩, ⟨13, true, (65231/200000)⟩, ⟨127, true, (37539/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 4, [81, 35, 79, 69, 42], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 6, [62, 19, 36, 61, 21], ⟨138, true, (120547/1000000)⟩⟩, ⟨.polynomial 9, [82, 36, 74, 70, 49], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 12, [2, 60, 76, 65, 49], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 13, [70, 57, 1, 60, 42], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 15, [66, 75, 30, 4, 65, 78, 48], ⟨356, true, (92457/500000)⟩⟩, ⟨.polynomial 17, [81, 4, 76, 67, 79, 66, 54], ⟨568, true, (3438/15625)⟩⟩, ⟨.polynomial 18, [74, 66, 72, 70, 34, 67, 48], ⟨467, true, (118437/1000000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (118437/1000000)⟩, ⟨568, true, (3438/15625)⟩, ⟨356, true, (92457/500000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨138, true, (120547/1000000)⟩, ⟨38, true, (97783/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [73, 3, 58, 76, 22, 63, 21], ⟨279, true, (132797/1000000)⟩⟩, ⟨.polynomial 20, [5, 80, 82, 67, 8, 61, 58], ⟨678, true, (94387/1000000)⟩⟩, ⟨.polynomial 21, [78, 60, 5, 75, 7, 2, 49], ⟨167, true, (3889/40000)⟩⟩, ⟨.polynomial 26, [78, 76, 3], ⟨247, true, (304437/1000000)⟩⟩, ⟨.polynomial 27, [67, 4, 1], ⟨146, true, (154331/500000)⟩⟩, ⟨.polynomial 28, [5, 29, 63], ⟨469, true, (39833/125000)⟩⟩, ⟨.polynomial 29, [68, 66, 3], ⟨156, true, (11329/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 9, 90, 36, 18, 77, 72], ⟨468, true, (8849/62500)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (8849/62500)⟩, ⟨156, true, (11329/40000)⟩, ⟨469, true, (39833/125000)⟩, ⟨146, true, (154331/500000)⟩, ⟨247, true, (304437/1000000)⟩, ⟨167, true, (3889/40000)⟩, ⟨678, true, (94387/1000000)⟩, ⟨279, true, (132797/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [65, 38, 90, 21, 15, 60], ⟨78, false, (308409/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [62, 69, 88, 91, 96, 11], ⟨357, true, (156427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [62, 11, 88, 93, 97, 17], ⟨36, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [63, 12, 89, 94, 68, 15], ⟨356, false, (236683/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 10, 90, 91, 101, 22, 89], ⟨236, true, (62631/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [38, 79, 86, 0, 101, 27, 29], ⟨16, true, (68299/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 9, 22, 89, 91, 84, 20], ⟨368, true, (47961/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [63, 78, 30, 11, 89, 18], ⟨479, true, (53801/500000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (53801/500000)⟩, ⟨368, true, (47961/500000)⟩, ⟨16, true, (68299/500000)⟩, ⟨236, true, (62631/500000)⟩, ⟨356, false, (236683/500000)⟩, ⟨36, true, (52381/500000)⟩, ⟨357, true, (156427/1000000)⟩, ⟨78, false, (308409/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨479, true, (53801/500000)⟩, ⟨368, true, (47961/500000)⟩, ⟨16, true, (68299/500000)⟩, ⟨236, true, (62631/500000)⟩, ⟨356, false, (236683/500000)⟩, ⟨36, true, (52381/500000)⟩, ⟨357, true, (156427/1000000)⟩, ⟨468, true, (8849/62500)⟩, ⟨156, true, (11329/40000)⟩, ⟨469, true, (39833/125000)⟩, ⟨247, true, (304437/1000000)⟩, ⟨167, true, (3889/40000)⟩, ⟨279, true, (132797/1000000)⟩, ⟨467, true, (118437/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨126, true, (13791/100000)⟩, ⟨569, true, (305837/1000000)⟩, ⟨14, true, (311237/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨247, false, (148643/250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115641855879/25100000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63485037/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56000279/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 19, 20, 21, 24, 25, 28, 41, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [21, 13, 47, 49, 48, 12], ⟨269, true, (129323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [24, 10, 0, 50, 25, 15], ⟨146, false, (128759/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [25, 11, 1, 51, 25], ⟨469, false, (163543/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 14, 16, 41, 42, 39, 21], ⟨579, true, (24749/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 38, 4, 17, 23, 6, 58], ⟨17, true, (32799/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 39, 5, 18, 55, 22, 21], ⟨127, true, (23643/125000)⟩⟩, ⟨.polynomial 30, [11, 8, 49], ⟨13, true, (8359/25000)⟩⟩, ⟨.polynomial 31, [12, 60, 48], ⟨37, true, (145381/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (145381/500000)⟩, ⟨13, true, (8359/25000)⟩, ⟨127, true, (23643/125000)⟩, ⟨17, true, (32799/250000)⟩, ⟨579, true, (24749/200000)⟩, ⟨469, false, (163543/250000)⟩, ⟨146, false, (128759/200000)⟩, ⟨269, true, (129323/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [66, 3, 46], ⟨14, true, (79299/250000)⟩⟩, ⟨.polynomial 33, [68, 61, 16], ⟨48, true, (10237/31250)⟩⟩, ⟨.polynomial 34, [13, 57, 51], ⟨237, true, (155631/500000)⟩⟩, ⟨.polynomial 36, [35, 5, 49], ⟨247, false, (594351/1000000)⟩⟩, ⟨.polynomial 35, [47, 8, 46], ⟨569, true, (61949/200000)⟩⟩, ⟨.polynomial 2, [63, 60, 62, 7, 1], ⟨126, true, (34547/250000)⟩⟩, ⟨.polynomial 3, [63, 26, 62, 61, 2], ⟨269, true, (129371/1000000)⟩⟩, ⟨.polynomial 4, [77, 30, 75, 66, 41], ⟨38, true, (1528/15625)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (1528/15625)⟩, ⟨269, true, (129371/1000000)⟩, ⟨126, true, (34547/250000)⟩, ⟨569, true, (61949/200000)⟩, ⟨247, false, (594351/1000000)⟩, ⟨237, true, (155631/500000)⟩, ⟨48, true, (10237/31250)⟩, ⟨14, true, (79299/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [60, 17, 31, 59, 20], ⟨138, true, (60859/500000)⟩⟩, ⟨.polynomial 9, [78, 31, 71, 67, 48], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 12, [2, 58, 73, 63, 48], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 13, [67, 55, 1, 58, 41], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 15, [64, 72, 28, 4, 63, 75, 47], ⟨356, true, (92487/500000)⟩⟩, ⟨.polynomial 17, [78, 4, 73, 65, 76, 64, 53], ⟨568, true, (220527/1000000)⟩⟩, ⟨.polynomial 18, [71, 64, 69, 68, 32, 65, 47], ⟨467, true, (743/6250)⟩⟩, ⟨.polynomial 19, [70, 3, 57, 73, 8, 61, 21], ⟨279, true, (133067/1000000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (133067/1000000)⟩, ⟨467, true, (743/6250)⟩, ⟨568, true, (220527/1000000)⟩, ⟨356, true, (92487/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨358, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨138, true, (60859/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [5, 77, 79, 65, 8, 59, 57], ⟨678, true, (23597/250000)⟩⟩, ⟨.polynomial 21, [75, 59, 5, 72, 7, 2, 48], ⟨167, true, (24319/250000)⟩⟩, ⟨.polynomial 26, [75, 73, 3], ⟨247, true, (3811/12500)⟩⟩, ⟨.polynomial 28, [4, 27, 61], ⟨469, true, (159741/500000)⟩⟩, ⟨.polynomial 29, [65, 63, 2], ⟨156, true, (70819/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 8, 86, 34, 19, 74, 69], ⟨468, true, (71253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [63, 36, 86, 22, 14, 58], ⟨78, false, (616691/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [60, 66, 84, 87, 91, 10], ⟨357, true, (78219/500000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (78219/500000)⟩, ⟨78, false, (616691/1000000)⟩, ⟨468, true, (71253/500000)⟩, ⟨156, true, (70819/250000)⟩, ⟨469, true, (159741/500000)⟩, ⟨247, true, (3811/12500)⟩, ⟨167, true, (24319/250000)⟩, ⟨678, true, (23597/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨357, true, (78219/500000)⟩, ⟨78, false, (616691/1000000)⟩, ⟨468, true, (71253/500000)⟩, ⟨156, true, (70819/250000)⟩, ⟨469, true, (159741/500000)⟩, ⟨247, true, (3811/12500)⟩, ⟨167, true, (24319/250000)⟩, ⟨678, true, (23597/250000)⟩, ⟨279, true, (133067/1000000)⟩, ⟨467, true, (743/6250)⟩, ⟨568, true, (220527/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨126, true, (34547/250000)⟩, ⟨569, true, (61949/200000)⟩, ⟨247, false, (594351/1000000)⟩, ⟨237, true, (155631/500000)⟩, ⟨14, true, (79299/250000)⟩, ⟨13, true, (8359/25000)⟩, ⟨127, true, (23643/125000)⟩, ⟨17, true, (32799/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115641855879/25100000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63485037/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56000279/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 19, 20, 21, 23, 25, 26, 27, 52, 55, 56, 57, 59, 60, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [27, 10, 48, 53, 56, 13], ⟨36, true, (20953/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 8, 49, 50, 59, 18, 48], ⟨236, true, (62957/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [24, 39, 45, 0, 59, 21, 23], ⟨16, true, (139199/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [27, 37, 23, 8, 47, 14], ⟨479, true, (26913/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [20, 13, 47, 49, 48, 12], ⟨269, true, (129413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [28, 9, 0, 50, 29, 16], ⟨146, false, (128741/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [29, 10, 1, 51, 29], ⟨469, false, (327041/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 13, 16, 41, 42, 39, 22], ⟨579, true, (62157/500000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (62157/500000)⟩, ⟨469, false, (327041/500000)⟩, ⟨146, false, (128741/200000)⟩, ⟨269, true, (129413/1000000)⟩, ⟨479, true, (26913/250000)⟩, ⟨16, true, (139199/1000000)⟩, ⟨236, true, (62957/500000)⟩, ⟨36, true, (20953/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 38, 4, 17, 26, 5, 58], ⟨17, true, (414/3125)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 39, 5, 18, 55, 23, 21], ⟨127, true, (189211/1000000)⟩⟩, ⟨.polynomial 30, [9, 7, 49], ⟨13, true, (84241/250000)⟩⟩, ⟨.polynomial 31, [10, 60, 48], ⟨37, true, (58153/200000)⟩⟩, ⟨.polynomial 32, [66, 3, 46], ⟨14, true, (3981/12500)⟩⟩, ⟨.polynomial 33, [68, 61, 15], ⟨48, true, (164253/500000)⟩⟩, ⟨.polynomial 34, [12, 57, 51], ⟨237, true, (155957/500000)⟩⟩, ⟨.polynomial 36, [39, 5, 49], ⟨247, false, (148571/250000)⟩⟩]
def state15 : List Endpoint := [⟨247, false, (148571/250000)⟩, ⟨237, true, (155957/500000)⟩, ⟨48, true, (164253/500000)⟩, ⟨14, true, (3981/12500)⟩, ⟨37, true, (58153/200000)⟩, ⟨13, true, (84241/250000)⟩, ⟨127, true, (189211/1000000)⟩, ⟨17, true, (414/3125)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 35, [47, 8, 46], ⟨569, true, (155157/500000)⟩⟩, ⟨.polynomial 2, [63, 60, 62, 7, 1], ⟨126, true, (69107/500000)⟩⟩, ⟨.polynomial 3, [63, 26, 62, 61, 2], ⟨269, true, (32357/250000)⟩⟩, ⟨.polynomial 15, [59, 67, 22, 32, 58, 70, 45], ⟨356, true, (184981/1000000)⟩⟩, ⟨.polynomial 18, [65, 58, 63, 62, 25, 59, 45], ⟨467, true, (59471/500000)⟩⟩, ⟨.polynomial 19, [64, 32, 51, 67, 2, 55, 15], ⟨279, true, (66547/500000)⟩⟩, ⟨.polynomial 21, [68, 52, 33, 65, 34, 1, 45], ⟨167, true, (97283/1000000)⟩⟩, ⟨.polynomial 26, [68, 66, 2], ⟨247, true, (152471/500000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (152471/500000)⟩, ⟨167, true, (97283/1000000)⟩, ⟨279, true, (66547/500000)⟩, ⟨467, true, (59471/500000)⟩, ⟨356, true, (184981/1000000)⟩, ⟨269, true, (32357/250000)⟩, ⟨126, true, (69107/500000)⟩, ⟨569, true, (155157/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [3, 20, 54], ⟨469, true, (159797/500000)⟩⟩, ⟨.polynomial 29, [58, 56, 2], ⟨156, true, (283283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 6, 79, 25, 12, 67, 62], ⟨468, true, (71351/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [56, 27, 79, 15, 40, 54], ⟨78, false, (15417/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [56, 59, 77, 80, 84, 8], ⟨357, true, (156439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 36, 77, 78, 87, 14, 76], ⟨236, true, (126013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [52, 67, 73, 0, 87, 19, 21], ⟨16, true, (13989/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [55, 65, 21, 7, 75, 42], ⟨479, true, (107659/1000000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (107659/1000000)⟩, ⟨16, true, (13989/100000)⟩, ⟨236, true, (126013/1000000)⟩, ⟨357, true, (156439/1000000)⟩, ⟨78, false, (15417/25000)⟩, ⟨468, true, (71351/500000)⟩, ⟨156, true, (283283/1000000)⟩, ⟨469, true, (159797/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨479, true, (107659/1000000)⟩, ⟨16, true, (13989/100000)⟩, ⟨236, true, (126013/1000000)⟩, ⟨357, true, (156439/1000000)⟩, ⟨468, true, (71351/500000)⟩, ⟨156, true, (283283/1000000)⟩, ⟨469, true, (159797/500000)⟩, ⟨247, true, (152471/500000)⟩, ⟨167, true, (97283/1000000)⟩, ⟨279, true, (66547/500000)⟩, ⟨467, true, (59471/500000)⟩, ⟨126, true, (69107/500000)⟩, ⟨569, true, (155157/500000)⟩, ⟨247, false, (148571/250000)⟩, ⟨14, true, (3981/12500)⟩, ⟨37, true, (58153/200000)⟩, ⟨36, true, (20953/200000)⟩, ⟨678, true, (23597/250000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (63485037/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56000279/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 19, 20, 31, 39, 43, 44, 45, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [13, 10, 40, 42, 41, 9], ⟨269, true, (16179/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [23, 7, 0, 43, 24, 19], ⟨146, false, (321843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [24, 8, 1, 44, 24], ⟨469, false, (654063/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 11, 13, 34, 35, 33, 15], ⟨579, true, (124397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 32, 4, 14, 18, 5, 51], ⟨17, true, (66389/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 33, 5, 15, 48, 16, 24], ⟨127, true, (189219/1000000)⟩⟩, ⟨.polynomial 30, [22, 7, 42], ⟨13, true, (67531/200000)⟩⟩, ⟨.polynomial 32, [58, 2, 38], ⟨14, true, (159389/500000)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (159389/500000)⟩, ⟨13, true, (67531/200000)⟩, ⟨127, true, (189219/1000000)⟩, ⟨17, true, (66389/500000)⟩, ⟨579, true, (124397/1000000)⟩, ⟨469, false, (654063/1000000)⟩, ⟨146, false, (321843/500000)⟩, ⟨269, true, (16179/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [60, 53, 12], ⟨48, true, (164351/500000)⟩⟩, ⟨.polynomial 34, [11, 49, 43], ⟨237, true, (312013/1000000)⟩⟩, ⟨.polynomial 36, [33, 4, 41], ⟨247, false, (148569/250000)⟩⟩, ⟨.polynomial 35, [40, 7, 39], ⟨569, true, (310397/1000000)⟩⟩, ⟨.polynomial 2, [55, 52, 54, 6, 1], ⟨126, true, (138217/1000000)⟩⟩, ⟨.polynomial 3, [55, 22, 54, 53, 2], ⟨269, true, (64717/500000)⟩⟩, ⟨.polynomial 15, [51, 59, 19, 34, 50, 62, 39], ⟨356, true, (92491/500000)⟩⟩, ⟨.polynomial 18, [57, 50, 55, 54, 22, 51, 39], ⟨467, true, (118951/1000000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (118951/1000000)⟩, ⟨356, true, (92491/500000)⟩, ⟨269, true, (64717/500000)⟩, ⟨126, true, (138217/1000000)⟩, ⟨569, true, (310397/1000000)⟩, ⟨247, false, (148569/250000)⟩, ⟨237, true, (312013/1000000)⟩, ⟨48, true, (164351/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 19, [56, 34, 44, 59, 2, 47, 14], ⟨279, true, (133099/1000000)⟩⟩, ⟨.polynomial 21, [60, 45, 35, 57, 36, 1, 39], ⟨167, true, (24321/250000)⟩⟩, ⟨.polynomial 26, [60, 58, 2], ⟨247, true, (304951/1000000)⟩⟩, ⟨.polynomial 28, [3, 19, 47], ⟨469, true, (31961/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 5, 70, 36, 11, 58, 53], ⟨468, true, (17843/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [48, 24, 70, 36, 41, 47], ⟨78, false, (616679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 39, 67, 68, 76, 12, 66], ⟨236, true, (31507/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [44, 57, 63, 0, 76, 16, 18], ⟨16, true, (4377/31250)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (4377/31250)⟩, ⟨236, true, (31507/250000)⟩, ⟨78, false, (616679/1000000)⟩, ⟨468, true, (17843/125000)⟩, ⟨469, true, (31961/100000)⟩, ⟨247, true, (304951/1000000)⟩, ⟨167, true, (24321/250000)⟩, ⟨279, true, (133099/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [47, 55, 18, 5, 65, 42], ⟨479, true, (5383/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [14, 9, 65, 67, 66, 8], ⟨269, true, (25887/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [48, 6, 0, 68, 49, 44], ⟨146, false, (643683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [49, 7, 1, 69, 49], ⟨469, false, (32703/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 10, 12, 59, 60, 58, 16], ⟨579, true, (124409/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 57, 4, 13, 21, 5, 76], ⟨17, true, (132849/1000000)⟩⟩, ⟨.polynomial 30, [46, 6, 66], ⟨13, true, (337829/1000000)⟩⟩, ⟨.polynomial 32, [82, 1, 62], ⟨14, true, (318849/1000000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (318849/1000000)⟩, ⟨13, true, (337829/1000000)⟩, ⟨17, true, (132849/1000000)⟩, ⟨579, true, (124409/1000000)⟩, ⟨469, false, (32703/50000)⟩, ⟨146, false, (643683/1000000)⟩, ⟨269, true, (25887/200000)⟩, ⟨479, true, (5383/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨14, true, (318849/1000000)⟩, ⟨13, true, (337829/1000000)⟩, ⟨17, true, (132849/1000000)⟩, ⟨579, true, (124409/1000000)⟩, ⟨469, false, (32703/50000)⟩, ⟨146, false, (643683/1000000)⟩, ⟨479, true, (5383/50000)⟩, ⟨236, true, (31507/250000)⟩, ⟨78, false, (616679/1000000)⟩, ⟨468, true, (17843/125000)⟩, ⟨247, true, (304951/1000000)⟩, ⟨167, true, (24321/250000)⟩, ⟨356, true, (92491/500000)⟩, ⟨126, true, (138217/1000000)⟩, ⟨36, true, (20953/200000)⟩, ⟨678, true, (23597/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨123, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56000279/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 17, 19, 48, 49, 53, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 33, [41, 35, 9], ⟨48, true, (41093/125000)⟩⟩, ⟨.polynomial 34, [8, 31, 26], ⟨237, true, (78007/250000)⟩⟩, ⟨.polynomial 35, [22, 5, 21], ⟨569, true, (310409/1000000)⟩⟩, ⟨.polynomial 18, [35, 29, 33, 32, 13, 30, 20], ⟨467, true, (14869/125000)⟩⟩, ⟨.polynomial 26, [36, 34, 0], ⟨247, true, (38119/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [23, 17, 44, 19, 4, 33, 29], ⟨468, true, (142753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 21, 41, 42, 49, 4, 40], ⟨236, true, (126031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [23, 32, 37, 0, 49, 8, 9], ⟨16, true, (70053/500000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (70053/500000)⟩, ⟨236, true, (126031/1000000)⟩, ⟨468, true, (142753/1000000)⟩, ⟨247, true, (38119/125000)⟩, ⟨467, true, (14869/125000)⟩, ⟨569, true, (310409/1000000)⟩, ⟨237, true, (78007/250000)⟩, ⟨48, true, (41093/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [13, 19, 4, 30, 31, 29, 5], ⟨579, true, (124411/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [13, 28, 15, 5, 9, 1, 46], ⟨17, true, (66433/500000)⟩⟩, ⟨.polynomial 30, [24, 2, 37], ⟨13, true, (337871/1000000)⟩⟩, ⟨.polynomial 32, [51, 1, 33], ⟨14, true, (159433/500000)⟩⟩, ⟨.polynomial 33, [53, 47, 6], ⟨48, true, (328753/1000000)⟩⟩, ⟨.polynomial 37, [6, 26, 40], ⟨123, true, (5582/15625)⟩⟩, ⟨.polynomial 35, [34, 5, 33], ⟨569, true, (310411/1000000)⟩⟩, ⟨.polynomial 18, [47, 41, 45, 44, 10, 42, 32], ⟨467, true, (118953/1000000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (118953/1000000)⟩, ⟨569, true, (310411/1000000)⟩, ⟨123, true, (5582/15625)⟩, ⟨48, true, (328753/1000000)⟩, ⟨14, true, (159433/500000)⟩, ⟨13, true, (337871/1000000)⟩, ⟨17, true, (66433/500000)⟩, ⟨579, true, (124411/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [34, 28, 55, 30, 3, 44, 40], ⟨468, true, (28551/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [33, 42, 47, 10, 59, 6, 7], ⟨16, true, (140117/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [22, 37, 24, 2, 6, 0, 55], ⟨17, true, (132871/1000000)⟩⟩, ⟨.polynomial 30, [33, 1, 46], ⟨13, true, (168941/500000)⟩⟩, ⟨.polynomial 32, [60, 1, 42], ⟨14, true, (318871/1000000)⟩⟩, ⟨.polynomial 33, [62, 56, 4], ⟨48, true, (65751/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [38, 47, 52, 15, 64, 2, 3], ⟨16, true, (140119/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [27, 42, 29, 7, 2, 0, 60], ⟨17, true, (16609/125000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (16609/125000)⟩, ⟨16, true, (140119/1000000)⟩, ⟨48, true, (65751/200000)⟩, ⟨14, true, (318871/1000000)⟩, ⟨13, true, (168941/500000)⟩, ⟨17, true, (132871/1000000)⟩, ⟨16, true, (140117/1000000)⟩, ⟨468, true, (28551/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨17, true, (16609/125000)⟩, ⟨16, true, (140119/1000000)⟩, ⟨48, true, (65751/200000)⟩, ⟨569, true, (310411/1000000)⟩, ⟨123, true, (5582/15625)⟩, ⟨236, true, (126031/1000000)⟩, ⟨36, true, (20953/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 9, 10, 17, 38, 40, 43, 49, 51, 54, 55, 57, 62, 66] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [6, 1, 10], ⟨13, true, (84471/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [8, 10, 12, 6, 16, 0, 1], ⟨16, true, (3503/25000)⟩⟩, ⟨.polynomial 30, [8, 0, 12], ⟨13, true, (67577/200000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (67577/200000)⟩, ⟨16, true, (3503/25000)⟩, ⟨13, true, (84471/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-67577/200000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-65751/200000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-5582/15625),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-310411/1000000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (67577/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((67577/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (65751/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((65751/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨123, true, (5582/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((5582/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (310411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((310411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(245499/500000)), ((31/251),(468907/1000000)), ((531093/1000000),(220/251)), ((218989/500000),(220/251)), ((502387/1000000),(220/251)), ((266437/500000),(220/251)), ((280909/1000000),(110777/200000)), ((43301/200000),(489481/1000000)), ((263571/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((182659/250000),1), ((31/251),(12169/25000)), ((31/251),(480307/1000000)), ((736703/1000000),1)]

def box0 : Box := [((31/251),(245499/500000)), ((31/251),(468907/1000000)), ((531093/1000000),(220/251)), ((218989/500000),(220/251)), ((251187/500000),(220/251)), ((266437/500000),(220/251)), ((35111/125000),(110777/200000)), ((43301/200000),(491407/1000000)), ((131747/500000),(83581/125000)), ((115879/250000),(156699/200000)), ((182659/250000),1), ((31/251),(48677/100000)), ((31/251),(480307/1000000)), ((736703/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(245499/500000)⟩, ⟨1,3,true,(218989/500000)⟩, ⟨2,10,true,(182659/250000)⟩, ⟨2,11,false,(48677/100000)⟩, ⟨3,1,false,(468907/1000000)⟩, ⟨3,2,true,(531093/1000000)⟩, ⟨4,13,true,(736703/1000000)⟩, ⟨5,5,true,(266437/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,4,true,(502387/1000000)⟩, ⟨7,7,false,(244751/500000)⟩, ⟨8,8,true,(263571/1000000)⟩, ⟨2,11,false,(12169/25000)⟩, ⟨9,6,true,(280909/1000000)⟩, ⟨7,7,false,(489481/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  exact coordinate_bounds p hbox hs hstate25


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmp
