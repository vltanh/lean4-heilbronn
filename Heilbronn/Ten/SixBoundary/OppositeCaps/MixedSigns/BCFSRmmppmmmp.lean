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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppm

/-! The scalar contradiction of the BC/FS route Rmmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmmp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-62821505671/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4482952096939/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((98287480959/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-861597/31500500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((775814954921/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6765771750647/345125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((198897501101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1426113926231/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (758167773/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (758167773/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-758167773/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5194437501237/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5194437501237/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10353951237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10353951237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 4 false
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (1,[123, 346]), (-1,[236, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [[(1,[14, 578]), (-1,[148, 57]), (-1,[18, 457]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 47, 43], ⟨346, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [59, 31, 57, 33, 15], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 2, [36, 31, 35, 32, 1], ⟨138, true, (104071/1000000)⟩⟩, ⟨.polynomial 3, [47, 27, 45, 29, 7], ⟨148, true, (8823/50000)⟩⟩, ⟨.polynomial 4, [62, 30, 56, 39, 6], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 5, [63, 26, 56, 37, 15], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 6, [50, 27, 46, 29, 6], ⟨127, true, (67021/500000)⟩⟩, ⟨.polynomial 7, [41, 29, 37, 33, 9], ⟨146, true, (168839/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (168839/1000000)⟩, ⟨127, true, (67021/500000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (8823/50000)⟩, ⟨138, true, (104071/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨346, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 56, 0, 63, 38, 61, 16], ⟨346, true, (13667/125000)⟩⟩, ⟨.polynomial 9, [66, 52, 39, 73, 65, 53, 16], ⟨16, true, (25699/200000)⟩⟩, ⟨.polynomial 10, [66, 51, 38, 74, 64, 53, 17], ⟨69, true, (95869/1000000)⟩⟩, ⟨.polynomial 11, [41, 53, 40, 55, 8, 54, 18], ⟨168, true, (3013/25000)⟩⟩, ⟨.polynomial 12, [47, 73, 7, 59, 70, 55, 28], ⟨256, true, (6057/62500)⟩⟩, ⟨.polynomial 13, [45, 74, 65, 60, 70, 0, 28], ⟨126, true, (29163/250000)⟩⟩, ⟨.polynomial 14, [49, 0, 40, 61, 46, 57, 17], ⟨256, true, (639/6250)⟩⟩, ⟨.polynomial 15, [79, 45, 58, 72, 76, 49, 20], ⟨46, true, (123591/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (123591/1000000)⟩, ⟨256, true, (639/6250)⟩, ⟨126, true, (29163/250000)⟩, ⟨256, true, (6057/62500)⟩, ⟨168, true, (3013/25000)⟩, ⟨69, true, (95869/1000000)⟩, ⟨16, true, (25699/200000)⟩, ⟨346, true, (13667/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 46, 1, 73, 77, 48, 21], ⟨56, true, (142329/1000000)⟩⟩, ⟨.polynomial 17, [1, 14, 65, 51, 70, 47, 31], ⟨468, true, (120439/1000000)⟩⟩, ⟨.polynomial 18, [1, 15, 66, 50, 68, 48, 32], ⟨568, true, (68197/500000)⟩⟩, ⟨.polynomial 19, [43, 12, 57, 42, 61, 40, 23], ⟨178, true, (3731/40000)⟩⟩, ⟨.polynomial 20, [78, 37, 72, 47, 77, 38, 22], ⟨79, true, (57703/500000)⟩⟩, ⟨.polynomial 21, [77, 11, 51], ⟨13, true, (62899/200000)⟩⟩, ⟨.polynomial 22, [78, 11, 50], ⟨39, true, (281869/1000000)⟩⟩, ⟨.polynomial 23, [7, 71, 5], ⟨48, true, (33703/100000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (33703/100000)⟩, ⟨39, true, (281869/1000000)⟩, ⟨13, true, (62899/200000)⟩, ⟨79, true, (57703/500000)⟩, ⟨178, true, (3731/40000)⟩, ⟨568, true, (68197/500000)⟩, ⟨468, true, (120439/1000000)⟩, ⟨56, true, (142329/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [7, 72, 5], ⟨58, true, (371723/1000000)⟩⟩, ⟨.polynomial 25, [76, 4, 43], ⟨59, true, (150703/500000)⟩⟩, ⟨.polynomial 26, [73, 69, 17], ⟨234, true, (36917/125000)⟩⟩, ⟨.polynomial 27, [74, 12, 25], ⟨235, true, (344513/1000000)⟩⟩, ⟨.polynomial 28, [75, 14, 58], ⟨123, true, (75663/250000)⟩⟩, ⟨.polynomial 29, [14, 65, 10], ⟨258, true, (165817/500000)⟩⟩, ⟨.polynomial 30, [24, 57, 48], ⟨359, true, (335273/1000000)⟩⟩, ⟨.polynomial 31, [52, 50, 11], ⟨158, true, (11171/40000)⟩⟩]
def state3 : List Endpoint := [⟨158, true, (11171/40000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨258, true, (165817/500000)⟩, ⟨123, true, (75663/250000)⟩, ⟨235, true, (344513/1000000)⟩, ⟨234, true, (36917/125000)⟩, ⟨59, true, (150703/500000)⟩, ⟨58, true, (371723/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [58], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [47, 63, 23, 89, 9, 66, 29], ⟨468, true, (139147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [48, 64, 24, 90, 9, 65, 2], ⟨568, true, (158523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [44, 0, 83, 18, 100, 7, 81], ⟨236, true, (59843/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [43, 27, 79, 0, 99, 94, 31], ⟨56, true, (57511/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [44, 28, 80, 1, 8, 81], ⟨126, true, (64141/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [45, 29, 81, 2, 44, 73], ⟨356, false, (7624/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [46, 30, 82, 3, 79, 71, 65], ⟨156, true, (162101/500000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (162101/500000)⟩, ⟨356, false, (7624/15625)⟩, ⟨126, true, (64141/500000)⟩, ⟨56, true, (57511/250000)⟩, ⟨236, true, (59843/500000)⟩, ⟨568, true, (158523/1000000)⟩, ⟨468, true, (139147/1000000)⟩, ⟨134, false, (721/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨156, true, (162101/500000)⟩, ⟨356, false, (7624/15625)⟩, ⟨126, true, (64141/500000)⟩, ⟨56, true, (57511/250000)⟩, ⟨236, true, (59843/500000)⟩, ⟨468, true, (139147/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, true, (11171/40000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨258, true, (165817/500000)⟩, ⟨234, true, (36917/125000)⟩, ⟨59, true, (150703/500000)⟩, ⟨48, true, (33703/100000)⟩, ⟨39, true, (281869/1000000)⟩, ⟨13, true, (62899/200000)⟩, ⟨46, true, (123591/1000000)⟩, ⟨256, true, (639/6250)⟩, ⟨168, true, (3013/25000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨245, true, (10353951237/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18, 24, 25, 28, 34, 38, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 83, 84, 85, 86, 88, 89, 91, 92, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [23, 19, 16, 4, 69, 14, 62], ⟨16, true, (76319/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [24, 20, 17, 5, 67, 14, 12], ⟨69, true, (15177/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [24, 47, 4, 6, 12, 51], ⟨346, true, (120939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [25, 48, 5, 7, 60, 53, 44], ⟨456, true, (78729/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [26, 49, 6, 8, 13, 50, 11], ⟨568, true, (80203/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [25, 40, 47, 23, 19, 67, 65], ⟨17, true, (4479/31250)⟩⟩, ⟨.polynomial 33, [18, 31], ⟨148, true, (99911/500000)⟩⟩, ⟨.polynomial 34, [71, 6, 52], ⟨13, true, (169319/500000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (169319/500000)⟩, ⟨148, true, (99911/500000)⟩, ⟨17, true, (4479/31250)⟩, ⟨568, true, (80203/500000)⟩, ⟨456, true, (78729/500000)⟩, ⟨346, true, (120939/1000000)⟩, ⟨69, true, (15177/100000)⟩, ⟨16, true, (76319/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 35, [72, 6, 51], ⟨39, true, (33777/100000)⟩⟩, ⟨.polynomial 36, [24, 68, 14], ⟨48, true, (177869/500000)⟩⟩, ⟨.polynomial 37, [71, 4, 47], ⟨15, true, (20583/62500)⟩⟩, ⟨.polynomial 38, [14, 70, 6], ⟨58, true, (9669/20000)⟩⟩, ⟨.polynomial 39, [11, 71, 29], ⟨18, true, (183079/500000)⟩⟩, ⟨.polynomial 0, [17, 68, 10], ⟨234, true, (2669/8000)⟩⟩, ⟨.polynomial 40, [69, 65, 19], ⟨248, true, (325147/1000000)⟩⟩, ⟨.polynomial 41, [1, 60, 19, 64, 37], ⟨346, true, (25267/200000)⟩⟩]
def state6 : List Endpoint := [⟨346, true, (25267/200000)⟩, ⟨248, true, (325147/1000000)⟩, ⟨234, true, (2669/8000)⟩, ⟨18, true, (183079/500000)⟩, ⟨58, true, (9669/20000)⟩, ⟨15, true, (20583/62500)⟩, ⟨48, true, (177869/500000)⟩, ⟨39, true, (33777/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 42, [63, 60, 62, 61, 17], ⟨138, true, (2967/25000)⟩⟩, ⟨.polynomial 43, [3, 58, 73, 67, 23], ⟨245, true, (209991/1000000)⟩⟩, ⟨.polynomial 4, [83, 59, 7, 68, 39], ⟨45, true, (107503/500000)⟩⟩, ⟨.polynomial 44, [1, 78, 15, 86, 74, 7, 47], ⟨256, true, (26273/250000)⟩⟩, ⟨.polynomial 45, [67, 79, 20, 83, 65, 8, 45], ⟨356, true, (16517/100000)⟩⟩, ⟨.polynomial 11, [66, 6, 65, 77, 4, 76, 45], ⟨168, true, (129081/1000000)⟩⟩, ⟨.polynomial 13, [69, 90, 11, 26, 14, 2, 54], ⟨126, true, (141773/1000000)⟩⟩, ⟨.polynomial 14, [73, 0, 64, 27, 70, 78, 29], ⟨256, true, (3473/25000)⟩⟩]
def state7 : List Endpoint := [⟨256, true, (3473/25000)⟩, ⟨126, true, (141773/1000000)⟩, ⟨168, true, (129081/1000000)⟩, ⟨356, true, (16517/100000)⟩, ⟨256, true, (26273/250000)⟩, ⟨45, true, (107503/500000)⟩, ⟨245, true, (209991/1000000)⟩, ⟨138, true, (2967/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [95, 69, 79, 16, 92, 73, 46], ⟨46, true, (26399/200000)⟩⟩, ⟨.polynomial 18, [28, 8, 84, 72, 13, 70, 56], ⟨568, true, (92063/500000)⟩⟩, ⟨.polynomial 46, [19, 87, 13, 66, 16, 63, 55], ⟨578, true, (113839/1000000)⟩⟩, ⟨.polynomial 47, [66, 21, 15, 65, 17, 64, 57], ⟨178, true, (66213/500000)⟩⟩, ⟨.polynomial 20, [93, 62, 17, 70, 20, 63, 49], ⟨79, true, (63537/500000)⟩⟩, ⟨.polynomial 23, [4, 88, 34], ⟨48, true, (182071/500000)⟩⟩, ⟨.polynomial 24, [33, 89, 4], ⟨58, true, (50717/100000)⟩⟩, ⟨.polynomial 25, [92, 2, 66], ⟨59, true, (156537/500000)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (156537/500000)⟩, ⟨58, true, (50717/100000)⟩, ⟨48, true, (182071/500000)⟩, ⟨79, true, (63537/500000)⟩, ⟨178, true, (66213/500000)⟩, ⟨578, true, (113839/1000000)⟩, ⟨568, true, (92063/500000)⟩, ⟨46, true, (26399/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨59, true, (156537/500000)⟩, ⟨58, true, (50717/100000)⟩, ⟨48, true, (182071/500000)⟩, ⟨178, true, (66213/500000)⟩, ⟨578, true, (113839/1000000)⟩, ⟨568, true, (92063/500000)⟩, ⟨46, true, (26399/200000)⟩, ⟨256, true, (3473/25000)⟩, ⟨126, true, (141773/1000000)⟩, ⟨168, true, (129081/1000000)⟩, ⟨356, true, (16517/100000)⟩, ⟨45, true, (107503/500000)⟩, ⟨346, true, (25267/200000)⟩, ⟨248, true, (325147/1000000)⟩, ⟨15, true, (20583/62500)⟩, ⟨39, true, (33777/100000)⟩, ⟨13, true, (169319/500000)⟩, ⟨148, true, (99911/500000)⟩, ⟨16, true, (76319/500000)⟩, ⟨56, true, (57511/250000)⟩, ⟨236, true, (59843/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 21, 23, 24, 25, 31, 35, 36, 38, 40, 50, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [20, 58, 12], ⟨234, true, (339021/1000000)⟩⟩, ⟨.polynomial 27, [21, 8, 11], ⟨235, true, (13243/31250)⟩⟩, ⟨.polynomial 28, [22, 10, 50], ⟨123, true, (354459/1000000)⟩⟩, ⟨.polynomial 29, [10, 57, 8], ⟨258, true, (208023/500000)⟩⟩, ⟨.polynomial 31, [44, 8, 7], ⟨158, true, (67853/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [41, 17, 11, 70, 19, 55, 49], ⟨156, true, (65347/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [40, 54, 24, 71, 7, 55, 1], ⟨568, true, (93031/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [37, 0, 68, 26, 79, 5, 67], ⟨236, true, (4003/31250)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (4003/31250)⟩, ⟨568, true, (93031/500000)⟩, ⟨156, true, (65347/200000)⟩, ⟨158, true, (67853/200000)⟩, ⟨258, true, (208023/500000)⟩, ⟨123, true, (354459/1000000)⟩, ⟨235, true, (13243/31250)⟩, ⟨234, true, (339021/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [36, 20, 66, 0, 78, 74, 19], ⟨56, true, (231857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [37, 21, 67, 1, 36, 62], ⟨356, false, (476767/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [37, 20, 17, 2, 79, 26, 24], ⟨16, true, (178521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [38, 21, 18, 3, 78, 26, 11], ⟨69, true, (43899/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [38, 60, 20, 4, 11, 64], ⟨346, true, (132669/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [39, 61, 21, 5, 26, 64, 30], ⟨468, true, (29289/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [40, 62, 22, 6, 10, 63, 9], ⟨568, true, (186317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [39, 53, 60, 38, 31, 29, 77], ⟨17, true, (76263/500000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (76263/500000)⟩, ⟨568, true, (186317/1000000)⟩, ⟨468, true, (29289/200000)⟩, ⟨346, true, (132669/1000000)⟩, ⟨69, true, (43899/250000)⟩, ⟨16, true, (178521/1000000)⟩, ⟨356, false, (476767/1000000)⟩, ⟨56, true, (231857/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [40, 54, 61, 39, 13, 73, 71], ⟨127, true, (15563/100000)⟩⟩, ⟨.polynomial 33, [19, 46], ⟨148, true, (26987/125000)⟩⟩, ⟨.polynomial 34, [83, 7, 66], ⟨13, true, (364521/1000000)⟩⟩, ⟨.polynomial 35, [84, 7, 65], ⟨39, true, (90399/250000)⟩⟩, ⟨.polynomial 36, [26, 81, 6], ⟨48, true, (4643/12500)⟩⟩, ⟨.polynomial 37, [84, 5, 61], ⟨15, true, (169263/500000)⟩⟩, ⟨.polynomial 38, [13, 83, 7], ⟨58, true, (255587/500000)⟩⟩, ⟨.polynomial 39, [12, 84, 32], ⟨18, true, (200301/500000)⟩⟩]
def state11 : List Endpoint := [⟨18, true, (200301/500000)⟩, ⟨58, true, (255587/500000)⟩, ⟨15, true, (169263/500000)⟩, ⟨48, true, (4643/12500)⟩, ⟨39, true, (90399/250000)⟩, ⟨13, true, (364521/1000000)⟩, ⟨148, true, (26987/125000)⟩, ⟨127, true, (15563/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [16, 82, 11], ⟨234, true, (70753/200000)⟩⟩, ⟨.polynomial 40, [83, 79, 11], ⟨248, true, (66489/200000)⟩⟩, ⟨.polynomial 48, [82, 9, 66], ⟨125, true, (34163/100000)⟩⟩, ⟨.polynomial 41, [2, 75, 19, 79, 53], ⟨346, true, (67373/500000)⟩⟩, ⟨.polynomial 42, [78, 75, 77, 76, 18], ⟨138, true, (6073/50000)⟩⟩, ⟨.polynomial 4, [95, 73, 7, 82, 54], ⟨45, true, (108151/500000)⟩⟩, ⟨.polynomial 45, [80, 91, 24, 94, 78, 7, 59], ⟨356, true, (84453/500000)⟩⟩, ⟨.polynomial 11, [79, 5, 78, 90, 2, 89, 59], ⟨168, true, (130501/1000000)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (130501/1000000)⟩, ⟨356, true, (84453/500000)⟩, ⟨45, true, (108151/500000)⟩, ⟨138, true, (6073/50000)⟩, ⟨346, true, (67373/500000)⟩, ⟨125, true, (34163/100000)⟩, ⟨248, true, (66489/200000)⟩, ⟨234, true, (70753/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨168, true, (130501/1000000)⟩, ⟨356, true, (84453/500000)⟩, ⟨45, true, (108151/500000)⟩, ⟨138, true, (6073/50000)⟩, ⟨346, true, (67373/500000)⟩, ⟨125, true, (34163/100000)⟩, ⟨248, true, (66489/200000)⟩, ⟨18, true, (200301/500000)⟩, ⟨58, true, (255587/500000)⟩, ⟨15, true, (169263/500000)⟩, ⟨48, true, (4643/12500)⟩, ⟨39, true, (90399/250000)⟩, ⟨13, true, (364521/1000000)⟩, ⟨148, true, (26987/125000)⟩, ⟨17, true, (76263/500000)⟩, ⟨468, true, (29289/200000)⟩, ⟨56, true, (231857/1000000)⟩, ⟨236, true, (4003/31250)⟩, ⟨256, true, (3473/25000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 23, 24, 39, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [48, 65, 9, 17, 12, 18, 33], ⟨126, true, (163449/1000000)⟩⟩, ⟨.polynomial 14, [52, 0, 43, 18, 49, 56, 20], ⟨256, true, (145887/1000000)⟩⟩, ⟨.polynomial 15, [70, 48, 57, 14, 67, 52, 26], ⟨46, true, (67821/500000)⟩⟩, ⟨.polynomial 18, [19, 6, 61, 51, 11, 49, 35], ⟨568, true, (23667/125000)⟩⟩, ⟨.polynomial 46, [17, 64, 11, 45, 14, 42, 34], ⟨578, true, (61009/500000)⟩⟩, ⟨.polynomial 47, [45, 19, 13, 44, 15, 43, 36], ⟨178, true, (69759/500000)⟩⟩, ⟨.polynomial 20, [69, 41, 15, 49, 18, 42, 29], ⟨79, true, (32699/250000)⟩⟩, ⟨.polynomial 23, [4, 65, 22], ⟨48, true, (375087/1000000)⟩⟩]
def state13 : List Endpoint := [⟨48, true, (375087/1000000)⟩, ⟨79, true, (32699/250000)⟩, ⟨178, true, (69759/500000)⟩, ⟨578, true, (61009/500000)⟩, ⟨568, true, (23667/125000)⟩, ⟨46, true, (67821/500000)⟩, ⟨256, true, (145887/1000000)⟩, ⟨126, true, (163449/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [68, 1, 44], ⟨59, true, (79199/250000)⟩⟩, ⟨.polynomial 26, [26, 64, 13], ⟨234, true, (177921/500000)⟩⟩, ⟨.polynomial 27, [27, 8, 11], ⟨235, true, (442889/1000000)⟩⟩, ⟨.polynomial 28, [28, 10, 57], ⟨123, true, (76909/200000)⟩⟩, ⟨.polynomial 29, [10, 64, 8], ⟨258, true, (428223/1000000)⟩⟩, ⟨.polynomial 31, [51, 8, 7], ⟨158, true, (44317/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [48, 18, 11, 76, 23, 62, 56], ⟨156, true, (164927/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [43, 11, 73, 31, 84, 4, 72], ⟨236, true, (32531/250000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (32531/250000)⟩, ⟨156, true, (164927/500000)⟩, ⟨158, true, (44317/125000)⟩, ⟨258, true, (428223/1000000)⟩, ⟨123, true, (76909/200000)⟩, ⟨235, true, (442889/1000000)⟩, ⟨234, true, (177921/500000)⟩, ⟨59, true, (79199/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [42, 20, 71, 0, 83, 79, 18], ⟨56, true, (232239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [43, 21, 72, 1, 42, 68], ⟨356, false, (237037/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [43, 19, 16, 2, 84, 30, 27], ⟨16, true, (94017/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [44, 20, 17, 3, 83, 30, 10], ⟨69, true, (183713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [44, 66, 19, 4, 10, 70], ⟨346, true, (136383/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [45, 67, 20, 5, 27, 70, 34], ⟨468, true, (15097/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [46, 68, 21, 6, 9, 69, 8], ⟨568, true, (191801/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 59, 66, 44, 35, 32, 82], ⟨17, true, (156859/1000000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (156859/1000000)⟩, ⟨568, true, (191801/1000000)⟩, ⟨468, true, (15097/100000)⟩, ⟨346, true, (136383/1000000)⟩, ⟨69, true, (183713/1000000)⟩, ⟨16, true, (94017/500000)⟩, ⟨356, false, (237037/500000)⟩, ⟨56, true, (232239/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [46, 60, 67, 45, 12, 29, 77], ⟨127, true, (31943/200000)⟩⟩, ⟨.polynomial 33, [17, 52], ⟨148, true, (44477/200000)⟩⟩, ⟨.polynomial 34, [88, 7, 72], ⟨13, true, (187017/500000)⟩⟩, ⟨.polynomial 35, [89, 7, 71], ⟨39, true, (369713/1000000)⟩⟩, ⟨.polynomial 36, [25, 86, 6], ⟨48, true, (94903/250000)⟩⟩, ⟨.polynomial 37, [89, 5, 67], ⟨15, true, (342859/1000000)⟩⟩, ⟨.polynomial 38, [13, 88, 7], ⟨58, true, (6463/12500)⟩⟩, ⟨.polynomial 39, [12, 89, 31], ⟨18, true, (82307/200000)⟩⟩]
def state16 : List Endpoint := [⟨18, true, (82307/200000)⟩, ⟨58, true, (6463/12500)⟩, ⟨15, true, (342859/1000000)⟩, ⟨48, true, (94903/250000)⟩, ⟨39, true, (369713/1000000)⟩, ⟨13, true, (187017/500000)⟩, ⟨148, true, (44477/200000)⟩, ⟨127, true, (31943/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨18, true, (82307/200000)⟩, ⟨58, true, (6463/12500)⟩, ⟨15, true, (342859/1000000)⟩, ⟨48, true, (94903/250000)⟩, ⟨39, true, (369713/1000000)⟩, ⟨13, true, (187017/500000)⟩, ⟨148, true, (44477/200000)⟩, ⟨127, true, (31943/200000)⟩, ⟨17, true, (156859/1000000)⟩, ⟨568, true, (191801/1000000)⟩, ⟨468, true, (15097/100000)⟩, ⟨346, true, (136383/1000000)⟩, ⟨356, false, (237037/500000)⟩, ⟨56, true, (232239/1000000)⟩, ⟨236, true, (32531/250000)⟩, ⟨156, true, (164927/500000)⟩, ⟨256, true, (145887/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 30, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 0, [14, 53, 11], ⟨234, true, (359507/1000000)⟩⟩, ⟨.polynomial 40, [54, 51, 11], ⟨248, true, (33697/100000)⟩⟩, ⟨.polynomial 48, [54, 9, 38], ⟨125, true, (69143/200000)⟩⟩, ⟨.polynomial 41, [2, 47, 17, 51, 25], ⟨346, true, (1369/10000)⟩⟩, ⟨.polynomial 42, [50, 47, 49, 48, 16], ⟨138, true, (2443/20000)⟩⟩, ⟨.polynomial 4, [66, 45, 7, 54, 26], ⟨45, true, (216913/1000000)⟩⟩, ⟨.polynomial 45, [52, 62, 21, 65, 50, 7, 31], ⟨356, true, (5313/31250)⟩⟩, ⟨.polynomial 11, [51, 5, 50, 61, 2, 60, 31], ⟨168, true, (32809/250000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (32809/250000)⟩, ⟨356, true, (5313/31250)⟩, ⟨45, true, (216913/1000000)⟩, ⟨138, true, (2443/20000)⟩, ⟨346, true, (1369/10000)⟩, ⟨125, true, (69143/200000)⟩, ⟨248, true, (33697/100000)⟩, ⟨234, true, (359507/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [54, 71, 10, 22, 13, 24, 39], ⟨126, true, (42339/250000)⟩⟩, ⟨.polynomial 14, [58, 0, 49, 23, 55, 62, 26], ⟨256, true, (36921/250000)⟩⟩, ⟨.polynomial 15, [76, 54, 63, 15, 73, 58, 32], ⟨46, true, (68491/500000)⟩⟩, ⟨.polynomial 46, [17, 69, 11, 50, 14, 47, 39], ⟨578, true, (125179/1000000)⟩⟩, ⟨.polynomial 47, [50, 20, 13, 49, 15, 48, 41], ⟨178, true, (70997/500000)⟩⟩, ⟨.polynomial 20, [74, 46, 15, 54, 18, 47, 34], ⟨79, true, (66133/500000)⟩⟩, ⟨.polynomial 23, [3, 70, 24], ⟨48, true, (47619/125000)⟩⟩, ⟨.polynomial 25, [73, 1, 49], ⟨59, true, (159133/500000)⟩⟩]
def state18 : List Endpoint := [⟨59, true, (159133/500000)⟩, ⟨48, true, (47619/125000)⟩, ⟨79, true, (66133/500000)⟩, ⟨178, true, (70997/500000)⟩, ⟨578, true, (125179/1000000)⟩, ⟨46, true, (68491/500000)⟩, ⟨256, true, (36921/250000)⟩, ⟨126, true, (42339/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [30, 69, 12], ⟨234, true, (45003/125000)⟩⟩, ⟨.polynomial 27, [31, 7, 10], ⟨235, true, (27989/62500)⟩⟩, ⟨.polynomial 28, [32, 9, 62], ⟨123, true, (2453/6250)⟩⟩, ⟨.polynomial 29, [9, 69, 28], ⟨258, true, (86497/200000)⟩⟩, ⟨.polynomial 31, [56, 8, 7], ⟨158, true, (360173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [53, 17, 10, 81, 23, 67, 61], ⟨156, true, (331133/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 31, 78, 35, 89, 4, 77], ⟨236, true, (16331/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 19, 76, 0, 88, 84, 17], ⟨56, true, (116197/500000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (116197/500000)⟩, ⟨236, true, (16331/125000)⟩, ⟨156, true, (331133/1000000)⟩, ⟨158, true, (360173/1000000)⟩, ⟨258, true, (86497/200000)⟩, ⟨123, true, (2453/6250)⟩, ⟨235, true, (27989/62500)⟩, ⟨234, true, (45003/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [48, 20, 77, 1, 47, 73], ⟨356, false, (236689/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [48, 18, 15, 2, 89, 30, 27], ⟨16, true, (191471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [49, 19, 16, 3, 88, 30, 10], ⟨69, true, (46589/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [49, 71, 18, 4, 10, 75], ⟨346, true, (3433/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [50, 72, 19, 5, 26, 75, 34], ⟨468, true, (15299/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [51, 73, 20, 6, 9, 74, 8], ⟨568, true, (7749/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 64, 71, 49, 35, 32, 87], ⟨17, true, (158569/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [51, 65, 72, 50, 12, 28, 82], ⟨127, true, (403/2500)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (403/2500)⟩, ⟨17, true, (158569/1000000)⟩, ⟨568, true, (7749/40000)⟩, ⟨468, true, (15299/100000)⟩, ⟨346, true, (3433/25000)⟩, ⟨69, true, (46589/250000)⟩, ⟨16, true, (191471/1000000)⟩, ⟨356, false, (236689/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨127, true, (403/2500)⟩, ⟨17, true, (158569/1000000)⟩, ⟨568, true, (7749/40000)⟩, ⟨468, true, (15299/100000)⟩, ⟨346, true, (3433/25000)⟩, ⟨69, true, (46589/250000)⟩, ⟨16, true, (191471/1000000)⟩, ⟨356, false, (236689/500000)⟩, ⟨56, true, (116197/500000)⟩, ⟨236, true, (16331/125000)⟩, ⟨156, true, (331133/1000000)⟩, ⟨48, true, (47619/125000)⟩, ⟨46, true, (68491/500000)⟩, ⟨256, true, (36921/250000)⟩, ⟨168, true, (32809/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 21, 22, 24, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [11, 23], ⟨148, true, (225863/1000000)⟩⟩, ⟨.polynomial 34, [59, 7, 43], ⟨13, true, (377471/1000000)⟩⟩, ⟨.polynomial 35, [60, 7, 42], ⟨39, true, (93089/250000)⟩⟩, ⟨.polynomial 36, [15, 57, 6], ⟨48, true, (95743/250000)⟩⟩, ⟨.polynomial 37, [60, 5, 38], ⟨15, true, (344569/1000000)⟩⟩, ⟨.polynomial 38, [13, 59, 7], ⟨58, true, (519119/1000000)⟩⟩, ⟨.polynomial 39, [12, 60, 20], ⟨18, true, (415707/1000000)⟩⟩, ⟨.polynomial 0, [16, 58, 11], ⟨234, true, (45121/125000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (45121/125000)⟩, ⟨18, true, (415707/1000000)⟩, ⟨58, true, (519119/1000000)⟩, ⟨15, true, (344569/1000000)⟩, ⟨48, true, (95743/250000)⟩, ⟨39, true, (93089/250000)⟩, ⟨13, true, (377471/1000000)⟩, ⟨148, true, (225863/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [59, 56, 11], ⟨248, true, (33899/100000)⟩⟩, ⟨.polynomial 48, [59, 9, 43], ⟨125, true, (217/625)⟩⟩, ⟨.polynomial 41, [2, 52, 19, 56, 30], ⟨346, true, (137453/1000000)⟩⟩, ⟨.polynomial 42, [55, 52, 54, 53, 18], ⟨138, true, (12233/100000)⟩⟩, ⟨.polynomial 4, [71, 50, 7, 59, 31], ⟨45, true, (108577/500000)⟩⟩, ⟨.polynomial 45, [57, 67, 23, 70, 55, 7, 36], ⟨356, true, (170431/1000000)⟩⟩, ⟨.polynomial 11, [56, 5, 55, 66, 2, 65, 36], ⟨168, true, (65773/500000)⟩⟩, ⟨.polynomial 13, [59, 76, 10, 24, 13, 28, 44], ⟨126, true, (85581/500000)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (85581/500000)⟩, ⟨168, true, (65773/500000)⟩, ⟨356, true, (170431/1000000)⟩, ⟨45, true, (108577/500000)⟩, ⟨138, true, (12233/100000)⟩, ⟨346, true, (137453/1000000)⟩, ⟨125, true, (217/625)⟩, ⟨248, true, (33899/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 14, [63, 0, 54, 25, 60, 67, 31], ⟨256, true, (37049/250000)⟩⟩, ⟨.polynomial 15, [81, 59, 68, 15, 78, 63, 37], ⟨46, true, (137467/1000000)⟩⟩, ⟨.polynomial 46, [17, 74, 11, 55, 14, 52, 44], ⟨578, true, (126539/1000000)⟩⟩, ⟨.polynomial 47, [55, 20, 13, 54, 15, 53, 46], ⟨178, true, (71479/500000)⟩⟩, ⟨.polynomial 20, [79, 51, 15, 59, 18, 52, 39], ⟨79, true, (33203/250000)⟩⟩, ⟨.polynomial 23, [3, 75, 24], ⟨48, true, (383457/1000000)⟩⟩, ⟨.polynomial 25, [78, 1, 54], ⟨59, true, (79703/250000)⟩⟩, ⟨.polynomial 26, [32, 74, 12], ⟨234, true, (361101/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (361101/1000000)⟩, ⟨59, true, (79703/250000)⟩, ⟨48, true, (383457/1000000)⟩, ⟨79, true, (33203/250000)⟩, ⟨178, true, (71479/500000)⟩, ⟨578, true, (126539/1000000)⟩, ⟨46, true, (137467/1000000)⟩, ⟨256, true, (37049/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [33, 7, 10], ⟨235, true, (17971/40000)⟩⟩, ⟨.polynomial 28, [34, 9, 67], ⟨123, true, (39481/100000)⟩⟩, ⟨.polynomial 29, [9, 74, 28], ⟨258, true, (434921/1000000)⟩⟩, ⟨.polynomial 31, [61, 8, 7], ⟨158, true, (362497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [58, 17, 10, 86, 23, 72, 66], ⟨156, true, (41451/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 31, 83, 37, 94, 4, 82], ⟨236, true, (65401/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [52, 19, 81, 0, 93, 89, 17], ⟨56, true, (58113/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [53, 20, 82, 1, 52, 78], ⟨356, false, (473173/1000000)⟩⟩]
def state24 : List Endpoint := [⟨356, false, (473173/1000000)⟩, ⟨56, true, (58113/250000)⟩, ⟨236, true, (65401/500000)⟩, ⟨156, true, (41451/125000)⟩, ⟨158, true, (362497/1000000)⟩, ⟨258, true, (434921/1000000)⟩, ⟨123, true, (39481/100000)⟩, ⟨235, true, (17971/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [53, 18, 15, 2, 94, 30, 27], ⟨16, true, (192687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [54, 19, 16, 3, 93, 30, 10], ⟨69, true, (93603/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [54, 76, 18, 4, 10, 80], ⟨346, true, (68787/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [55, 77, 19, 5, 26, 80, 34], ⟨468, true, (76997/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [56, 78, 20, 6, 9, 79, 8], ⟨568, true, (194591/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 69, 76, 54, 35, 32, 92], ⟨17, true, (31841/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [56, 70, 77, 55, 12, 28, 87], ⟨127, true, (161671/1000000)⟩⟩, ⟨.polynomial 33, [17, 62], ⟨148, true, (56837/250000)⟩⟩]
def state25 : List Endpoint := [⟨148, true, (56837/250000)⟩, ⟨127, true, (161671/1000000)⟩, ⟨17, true, (31841/200000)⟩, ⟨568, true, (194591/1000000)⟩, ⟨468, true, (76997/500000)⟩, ⟨346, true, (68787/500000)⟩, ⟨69, true, (93603/500000)⟩, ⟨16, true, (192687/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨148, true, (56837/250000)⟩, ⟨127, true, (161671/1000000)⟩, ⟨17, true, (31841/200000)⟩, ⟨568, true, (194591/1000000)⟩, ⟨468, true, (76997/500000)⟩, ⟨346, true, (68787/500000)⟩, ⟨69, true, (93603/500000)⟩, ⟨16, true, (192687/1000000)⟩, ⟨356, false, (473173/1000000)⟩, ⟨56, true, (58113/250000)⟩, ⟨236, true, (65401/500000)⟩, ⟨156, true, (41451/125000)⟩, ⟨46, true, (137467/1000000)⟩, ⟨256, true, (37049/250000)⟩, ⟨168, true, (65773/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 23, 25, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [58, 7, 42], ⟨13, true, (378687/1000000)⟩⟩, ⟨.polynomial 35, [59, 7, 41], ⟨39, true, (186603/500000)⟩⟩, ⟨.polynomial 36, [14, 56, 6], ⟨48, true, (384461/1000000)⟩⟩, ⟨.polynomial 37, [59, 5, 37], ⟨15, true, (69041/200000)⟩⟩, ⟨.polynomial 38, [13, 58, 7], ⟨58, true, (520043/1000000)⟩⟩, ⟨.polynomial 39, [12, 59, 19], ⟨18, true, (417233/1000000)⟩⟩, ⟨.polynomial 0, [16, 57, 11], ⟨234, true, (11293/31250)⟩⟩, ⟨.polynomial 40, [58, 55, 11], ⟨248, true, (169997/500000)⟩⟩]
def state26 : List Endpoint := [⟨248, true, (169997/500000)⟩, ⟨234, true, (11293/31250)⟩, ⟨18, true, (417233/1000000)⟩, ⟨58, true, (520043/1000000)⟩, ⟨15, true, (69041/200000)⟩, ⟨48, true, (384461/1000000)⟩, ⟨39, true, (186603/500000)⟩, ⟨13, true, (378687/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [58, 9, 42], ⟨125, true, (347671/1000000)⟩⟩, ⟨.polynomial 41, [2, 51, 19, 55, 29], ⟨346, true, (34403/250000)⟩⟩, ⟨.polynomial 42, [54, 51, 53, 52, 18], ⟨138, true, (122383/1000000)⟩⟩, ⟨.polynomial 4, [70, 49, 7, 58, 30], ⟨45, true, (54311/250000)⟩⟩, ⟨.polynomial 45, [56, 66, 23, 69, 54, 7, 35], ⟨356, true, (42651/250000)⟩⟩, ⟨.polynomial 11, [55, 5, 54, 65, 2, 64, 35], ⟨168, true, (26339/200000)⟩⟩, ⟨.polynomial 13, [58, 75, 10, 24, 13, 27, 43], ⟨126, true, (5367/31250)⟩⟩, ⟨.polynomial 14, [62, 0, 53, 25, 59, 66, 30], ⟨256, true, (29671/200000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (29671/200000)⟩, ⟨126, true, (5367/31250)⟩, ⟨168, true, (26339/200000)⟩, ⟨356, true, (42651/250000)⟩, ⟨45, true, (54311/250000)⟩, ⟨138, true, (122383/1000000)⟩, ⟨346, true, (34403/250000)⟩, ⟨125, true, (347671/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 15, [80, 58, 67, 15, 77, 62, 36], ⟨46, true, (68819/500000)⟩⟩, ⟨.polynomial 46, [17, 73, 11, 54, 14, 51, 43], ⟨578, true, (63547/500000)⟩⟩, ⟨.polynomial 47, [54, 20, 13, 53, 15, 52, 45], ⟨178, true, (143369/1000000)⟩⟩, ⟨.polynomial 20, [78, 50, 15, 58, 18, 51, 38], ⟨79, true, (8313/62500)⟩⟩, ⟨.polynomial 23, [3, 74, 24], ⟨48, true, (48079/125000)⟩⟩, ⟨.polynomial 25, [77, 1, 53], ⟨59, true, (9969/31250)⟩⟩, ⟨.polynomial 26, [32, 73, 12], ⟨234, true, (180707/500000)⟩⟩, ⟨.polynomial 27, [33, 7, 10], ⟨235, true, (449761/1000000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (449761/1000000)⟩, ⟨234, true, (180707/500000)⟩, ⟨59, true, (9969/31250)⟩, ⟨48, true, (48079/125000)⟩, ⟨79, true, (8313/62500)⟩, ⟨178, true, (143369/1000000)⟩, ⟨578, true, (63547/500000)⟩, ⟨46, true, (68819/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [34, 9, 66], ⟨123, true, (197773/500000)⟩⟩, ⟨.polynomial 29, [9, 73, 28], ⟨258, true, (217973/500000)⟩⟩, ⟨.polynomial 31, [60, 8, 7], ⟨158, true, (363463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [57, 17, 10, 85, 23, 71, 65], ⟨156, true, (165889/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 31, 82, 37, 93, 4, 81], ⟨236, true, (130853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 19, 80, 0, 92, 88, 17], ⟨56, true, (232473/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [52, 20, 81, 1, 51, 77], ⟨356, false, (236553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 18, 15, 2, 93, 30, 27], ⟨16, true, (96557/500000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (96557/500000)⟩, ⟨356, false, (236553/500000)⟩, ⟨56, true, (232473/1000000)⟩, ⟨236, true, (130853/1000000)⟩, ⟨156, true, (165889/500000)⟩, ⟨158, true, (363463/1000000)⟩, ⟨258, true, (217973/500000)⟩, ⟨123, true, (197773/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [53, 19, 16, 3, 92, 30, 10], ⟨69, true, (187481/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [53, 75, 18, 4, 10, 79], ⟨346, true, (34413/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [54, 76, 19, 5, 26, 79, 34], ⟨468, true, (3861/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [55, 77, 20, 6, 9, 78, 8], ⟨568, true, (48737/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 68, 75, 53, 35, 32, 91], ⟨17, true, (159433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [55, 69, 76, 54, 12, 28, 86], ⟨127, true, (8091/50000)⟩⟩, ⟨.polynomial 33, [17, 61], ⟨148, true, (45609/200000)⟩⟩, ⟨.polynomial 34, [97, 7, 81], ⟨13, true, (189557/500000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (189557/500000)⟩, ⟨148, true, (45609/200000)⟩, ⟨127, true, (8091/50000)⟩, ⟨17, true, (159433/1000000)⟩, ⟨568, true, (48737/250000)⟩, ⟨468, true, (3861/25000)⟩, ⟨346, true, (34413/250000)⟩, ⟨69, true, (187481/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨13, true, (189557/500000)⟩, ⟨148, true, (45609/200000)⟩, ⟨127, true, (8091/50000)⟩, ⟨17, true, (159433/1000000)⟩, ⟨568, true, (48737/250000)⟩, ⟨468, true, (3861/25000)⟩, ⟨346, true, (34413/250000)⟩, ⟨69, true, (187481/1000000)⟩, ⟨16, true, (96557/500000)⟩, ⟨356, false, (236553/500000)⟩, ⟨56, true, (232473/1000000)⟩, ⟨236, true, (130853/1000000)⟩, ⟨156, true, (165889/500000)⟩, ⟨46, true, (68819/500000)⟩, ⟨256, true, (29671/200000)⟩, ⟨168, true, (26339/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 24, 26, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [59, 7, 41], ⟨39, true, (373481/1000000)⟩⟩, ⟨.polynomial 36, [14, 56, 6], ⟨48, true, (192539/500000)⟩⟩, ⟨.polynomial 37, [59, 5, 37], ⟨15, true, (345433/1000000)⟩⟩, ⟨.polynomial 38, [13, 58, 7], ⟨58, true, (520421/1000000)⟩⟩, ⟨.polynomial 39, [12, 59, 19], ⟨18, true, (417809/1000000)⟩⟩, ⟨.polynomial 0, [16, 57, 11], ⟨234, true, (72301/200000)⟩⟩, ⟨.polynomial 40, [58, 55, 11], ⟨248, true, (8511/25000)⟩⟩, ⟨.polynomial 48, [58, 9, 42], ⟨125, true, (17391/50000)⟩⟩]
def state31 : List Endpoint := [⟨125, true, (17391/50000)⟩, ⟨248, true, (8511/25000)⟩, ⟨234, true, (72301/200000)⟩, ⟨18, true, (417809/1000000)⟩, ⟨58, true, (520421/1000000)⟩, ⟨15, true, (345433/1000000)⟩, ⟨48, true, (192539/500000)⟩, ⟨39, true, (373481/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [2, 51, 19, 55, 29], ⟨346, true, (2151/15625)⟩⟩, ⟨.polynomial 42, [54, 51, 53, 52, 18], ⟨138, true, (153/1250)⟩⟩, ⟨.polynomial 4, [70, 49, 7, 58, 30], ⟨45, true, (54319/250000)⟩⟩, ⟨.polynomial 45, [56, 66, 23, 69, 54, 7, 35], ⟨356, true, (170671/1000000)⟩⟩, ⟨.polynomial 11, [55, 5, 54, 65, 2, 64, 35], ⟨168, true, (1647/12500)⟩⟩, ⟨.polynomial 13, [58, 75, 10, 24, 13, 27, 43], ⟨126, true, (171939/1000000)⟩⟩, ⟨.polynomial 14, [62, 0, 53, 25, 59, 66, 30], ⟨256, true, (18551/125000)⟩⟩, ⟨.polynomial 15, [80, 58, 67, 15, 77, 62, 36], ⟨46, true, (68849/500000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (68849/500000)⟩, ⟨256, true, (18551/125000)⟩, ⟨126, true, (171939/1000000)⟩, ⟨168, true, (1647/12500)⟩, ⟨356, true, (170671/1000000)⟩, ⟨45, true, (54319/250000)⟩, ⟨138, true, (153/1250)⟩, ⟨346, true, (2151/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [17, 73, 11, 54, 14, 51, 43], ⟨578, true, (3979/31250)⟩⟩, ⟨.polynomial 47, [54, 20, 13, 53, 15, 52, 45], ⟨178, true, (71767/500000)⟩⟩, ⟨.polynomial 20, [78, 50, 15, 58, 18, 51, 38], ⟨79, true, (66539/500000)⟩⟩, ⟨.polynomial 23, [3, 74, 24], ⟨48, true, (192569/500000)⟩⟩, ⟨.polynomial 25, [77, 1, 53], ⟨59, true, (159539/500000)⟩⟩, ⟨.polynomial 26, [32, 73, 12], ⟨234, true, (361517/1000000)⟩⟩, ⟨.polynomial 27, [33, 7, 10], ⟨235, true, (112483/250000)⟩⟩, ⟨.polynomial 28, [34, 9, 66], ⟨123, true, (24737/62500)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (24737/62500)⟩, ⟨235, true, (112483/250000)⟩, ⟨234, true, (361517/1000000)⟩, ⟨59, true, (159539/500000)⟩, ⟨48, true, (192569/500000)⟩, ⟨79, true, (66539/500000)⟩, ⟨178, true, (71767/500000)⟩, ⟨578, true, (3979/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 29, [9, 73, 28], ⟨258, true, (109089/250000)⟩⟩, ⟨.polynomial 31, [60, 8, 7], ⟨158, true, (181931/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [57, 17, 10, 85, 23, 71, 65], ⟨156, true, (165919/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 31, 82, 37, 93, 4, 81], ⟨236, true, (16359/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 19, 80, 0, 92, 88, 17], ⟨56, true, (232481/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [52, 20, 81, 1, 51, 77], ⟨356, false, (11827/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 18, 15, 2, 93, 30, 27], ⟨16, true, (12079/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [53, 19, 16, 3, 92, 30, 10], ⟨69, true, (187573/1000000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (187573/1000000)⟩, ⟨16, true, (12079/62500)⟩, ⟨356, false, (11827/25000)⟩, ⟨56, true, (232481/1000000)⟩, ⟨236, true, (16359/125000)⟩, ⟨156, true, (165919/500000)⟩, ⟨158, true, (181931/500000)⟩, ⟨258, true, (109089/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [53, 75, 18, 4, 10, 79], ⟨346, true, (137679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [54, 76, 19, 5, 26, 79, 34], ⟨468, true, (30929/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [55, 77, 20, 6, 9, 78, 8], ⟨568, true, (195093/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 68, 75, 53, 35, 32, 91], ⟨17, true, (79757/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [55, 69, 76, 54, 12, 28, 86], ⟨127, true, (161869/1000000)⟩⟩, ⟨.polynomial 33, [17, 61], ⟨148, true, (45669/200000)⟩⟩, ⟨.polynomial 34, [97, 7, 81], ⟨13, true, (5926/15625)⟩⟩, ⟨.polynomial 35, [98, 7, 80], ⟨39, true, (373573/1000000)⟩⟩]
def state35 : List Endpoint := [⟨39, true, (373573/1000000)⟩, ⟨13, true, (5926/15625)⟩, ⟨148, true, (45669/200000)⟩, ⟨127, true, (161869/1000000)⟩, ⟨17, true, (79757/500000)⟩, ⟨568, true, (195093/1000000)⟩, ⟨468, true, (30929/200000)⟩, ⟨346, true, (137679/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨39, true, (373573/1000000)⟩, ⟨13, true, (5926/15625)⟩, ⟨148, true, (45669/200000)⟩, ⟨127, true, (161869/1000000)⟩, ⟨17, true, (79757/500000)⟩, ⟨568, true, (195093/1000000)⟩, ⟨468, true, (30929/200000)⟩, ⟨346, true, (137679/1000000)⟩, ⟨16, true, (12079/62500)⟩, ⟨356, false, (11827/25000)⟩, ⟨56, true, (232481/1000000)⟩, ⟨236, true, (16359/125000)⟩, ⟨156, true, (165919/500000)⟩, ⟨46, true, (68849/500000)⟩, ⟨256, true, (18551/125000)⟩, ⟨168, true, (1647/12500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 24, 25, 27, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 36, [13, 55, 6], ⟨48, true, (385343/1000000)⟩⟩, ⟨.polynomial 37, [58, 5, 36], ⟨15, true, (172757/500000)⟩⟩, ⟨.polynomial 38, [12, 57, 7], ⟨58, true, (260287/500000)⟩⟩, ⟨.polynomial 39, [11, 58, 18], ⟨18, true, (52253/125000)⟩⟩, ⟨.polynomial 0, [15, 56, 11], ⟨234, true, (361551/1000000)⟩⟩, ⟨.polynomial 40, [57, 54, 11], ⟨248, true, (68129/200000)⟩⟩, ⟨.polynomial 48, [57, 9, 41], ⟨125, true, (347869/1000000)⟩⟩, ⟨.polynomial 41, [2, 50, 18, 54, 28], ⟨346, true, (137683/1000000)⟩⟩]
def state36 : List Endpoint := [⟨346, true, (137683/1000000)⟩, ⟨125, true, (347869/1000000)⟩, ⟨248, true, (68129/200000)⟩, ⟨234, true, (361551/1000000)⟩, ⟨18, true, (52253/125000)⟩, ⟨58, true, (260287/500000)⟩, ⟨15, true, (172757/500000)⟩, ⟨48, true, (385343/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [53, 50, 52, 51, 17], ⟨138, true, (122407/1000000)⟩⟩, ⟨.polynomial 4, [69, 48, 7, 57, 29], ⟨45, true, (217287/1000000)⟩⟩, ⟨.polynomial 45, [55, 65, 22, 68, 53, 7, 34], ⟨356, true, (85349/500000)⟩⟩, ⟨.polynomial 11, [54, 5, 53, 64, 2, 63, 34], ⟨168, true, (13179/100000)⟩⟩, ⟨.polynomial 13, [57, 74, 10, 23, 13, 26, 42], ⟨126, true, (172007/1000000)⟩⟩, ⟨.polynomial 14, [61, 0, 52, 24, 58, 65, 29], ⟨256, true, (148427/1000000)⟩⟩, ⟨.polynomial 15, [79, 57, 66, 15, 76, 61, 35], ⟨46, true, (137719/1000000)⟩⟩, ⟨.polynomial 46, [17, 72, 11, 53, 14, 50, 42], ⟨578, true, (1991/15625)⟩⟩]
def state37 : List Endpoint := [⟨578, true, (1991/15625)⟩, ⟨46, true, (137719/1000000)⟩, ⟨256, true, (148427/1000000)⟩, ⟨126, true, (172007/1000000)⟩, ⟨168, true, (13179/100000)⟩, ⟨356, true, (85349/500000)⟩, ⟨45, true, (217287/1000000)⟩, ⟨138, true, (122407/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 47, [53, 20, 13, 52, 15, 51, 44], ⟨178, true, (143601/1000000)⟩⟩, ⟨.polynomial 20, [77, 49, 15, 57, 18, 50, 37], ⟨79, true, (66551/500000)⟩⟩, ⟨.polynomial 23, [3, 73, 24], ⟨48, true, (96341/250000)⟩⟩, ⟨.polynomial 25, [76, 1, 52], ⟨59, true, (159551/500000)⟩⟩, ⟨.polynomial 26, [31, 72, 12], ⟨234, true, (72311/200000)⟩⟩, ⟨.polynomial 27, [32, 7, 10], ⟨235, true, (449997/1000000)⟩⟩, ⟨.polynomial 28, [33, 9, 65], ⟨123, true, (395879/1000000)⟩⟩, ⟨.polynomial 29, [9, 72, 28], ⟨258, true, (10913/25000)⟩⟩]
def state38 : List Endpoint := [⟨258, true, (10913/25000)⟩, ⟨123, true, (395879/1000000)⟩, ⟨235, true, (449997/1000000)⟩, ⟨234, true, (72311/200000)⟩, ⟨59, true, (159551/500000)⟩, ⟨48, true, (96341/250000)⟩, ⟨79, true, (66551/500000)⟩, ⟨178, true, (143601/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 31, [59, 8, 7], ⟨158, true, (14561/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 17, 10, 84, 23, 70, 64], ⟨156, true, (16593/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 31, 81, 36, 92, 4, 80], ⟨236, true, (130879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 19, 79, 0, 91, 87, 17], ⟨56, true, (232483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [50, 17, 14, 1, 91, 29, 26], ⟨16, true, (193317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [51, 18, 15, 2, 90, 29, 9], ⟨69, true, (37521/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [51, 73, 17, 3, 9, 77], ⟨346, true, (137689/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [52, 74, 18, 4, 25, 77, 33], ⟨468, true, (30947/200000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (30947/200000)⟩, ⟨346, true, (137689/1000000)⟩, ⟨69, true, (37521/200000)⟩, ⟨16, true, (193317/1000000)⟩, ⟨56, true, (232483/1000000)⟩, ⟨236, true, (130879/1000000)⟩, ⟨156, true, (16593/50000)⟩, ⟨158, true, (14561/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨468, true, (30947/200000)⟩, ⟨346, true, (137689/1000000)⟩, ⟨69, true, (37521/200000)⟩, ⟨16, true, (193317/1000000)⟩, ⟨56, true, (232483/1000000)⟩, ⟨236, true, (130879/1000000)⟩, ⟨156, true, (16593/50000)⟩, ⟨158, true, (14561/40000)⟩, ⟨258, true, (10913/25000)⟩, ⟨123, true, (395879/1000000)⟩, ⟨48, true, (96341/250000)⟩, ⟨46, true, (137719/1000000)⟩, ⟨256, true, (148427/1000000)⟩, ⟨126, true, (172007/1000000)⟩, ⟨168, true, (13179/100000)⟩, ⟨125, true, (347869/1000000)⟩, ⟨15, true, (172757/500000)⟩, ⟨13, true, (5926/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 17, 18, 19, 20, 25, 30, 33, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [23, 44, 13, 5, 8, 45, 7], ⟨568, true, (195151/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [22, 36, 43, 21, 18, 17, 57], ⟨17, true, (159543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [23, 37, 44, 22, 11, 17, 53], ⟨127, true, (80943/500000)⟩⟩, ⟨.polynomial 33, [13, 29], ⟨148, true, (228479/1000000)⟩⟩, ⟨.polynomial 34, [63, 7, 48], ⟨13, true, (379317/1000000)⟩⟩, ⟨.polynomial 35, [64, 7, 48], ⟨39, true, (74721/200000)⟩⟩, ⟨.polynomial 36, [17, 61, 6], ⟨48, true, (192727/500000)⟩⟩, ⟨.polynomial 37, [64, 5, 44], ⟨15, true, (345543/1000000)⟩⟩]
def state40 : List Endpoint := [⟨15, true, (345543/1000000)⟩, ⟨48, true, (192727/500000)⟩, ⟨39, true, (74721/200000)⟩, ⟨13, true, (379317/1000000)⟩, ⟨148, true, (228479/1000000)⟩, ⟨127, true, (80943/500000)⟩, ⟨17, true, (159543/1000000)⟩, ⟨568, true, (195151/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [12, 63, 7], ⟨58, true, (260317/500000)⟩⟩, ⟨.polynomial 39, [12, 64, 23], ⟨18, true, (418107/1000000)⟩⟩, ⟨.polynomial 0, [15, 63, 11], ⟨234, true, (11299/31250)⟩⟩, ⟨.polynomial 40, [64, 61, 11], ⟨248, true, (68147/200000)⟩⟩, ⟨.polynomial 48, [64, 9, 49], ⟨125, true, (173943/500000)⟩⟩, ⟨.polynomial 41, [2, 57, 18, 61, 36], ⟨346, true, (13769/100000)⟩⟩, ⟨.polynomial 4, [74, 55, 6, 63, 36], ⟨45, true, (217291/1000000)⟩⟩, ⟨.polynomial 45, [61, 70, 21, 73, 59, 6, 41], ⟨356, true, (42677/250000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (42677/250000)⟩, ⟨45, true, (217291/1000000)⟩, ⟨346, true, (13769/100000)⟩, ⟨125, true, (173943/500000)⟩, ⟨248, true, (68147/200000)⟩, ⟨234, true, (11299/31250)⟩, ⟨18, true, (418107/1000000)⟩, ⟨58, true, (260317/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 13, [62, 78, 8, 21, 11, 28, 48], ⟨126, true, (172031/1000000)⟩⟩, ⟨.polynomial 14, [66, 0, 58, 22, 63, 70, 35], ⟨256, true, (74217/500000)⟩⟩, ⟨.polynomial 15, [83, 62, 71, 13, 80, 66, 41], ⟨46, true, (137727/1000000)⟩⟩, ⟨.polynomial 46, [15, 76, 9, 59, 12, 56, 48], ⟨578, true, (25493/200000)⟩⟩, ⟨.polynomial 47, [59, 18, 11, 58, 13, 57, 50], ⟨178, true, (35907/250000)⟩⟩, ⟨.polynomial 20, [81, 55, 13, 63, 16, 56, 43], ⟨79, true, (133111/1000000)⟩⟩, ⟨.polynomial 25, [79, 0, 57], ⟨59, true, (319111/1000000)⟩⟩, ⟨.polynomial 26, [28, 76, 9], ⟨234, true, (361569/1000000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (361569/1000000)⟩, ⟨59, true, (319111/1000000)⟩, ⟨79, true, (133111/1000000)⟩, ⟨178, true, (35907/250000)⟩, ⟨578, true, (25493/200000)⟩, ⟨46, true, (137727/1000000)⟩, ⟨256, true, (74217/500000)⟩, ⟨126, true, (172031/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 27, [29, 6, 8], ⟨235, true, (450021/1000000)⟩⟩, ⟨.polynomial 28, [30, 8, 69], ⟨123, true, (39591/100000)⟩⟩, ⟨.polynomial 29, [8, 76, 25], ⟨258, true, (87317/200000)⟩⟩, ⟨.polynomial 31, [64, 7, 6], ⟨158, true, (364093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [61, 14, 9, 87, 20, 74, 69], ⟨156, true, (82967/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 15, 10, 88, 86, 49, 69], ⟨567, true, (102379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [61, 74, 33, 89, 8, 72, 64], ⟨679, true, (24663/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 30, 86, 35, 97, 6, 85], ⟨236, true, (130881/1000000)⟩⟩]
def state43 : List Endpoint := [⟨236, true, (130881/1000000)⟩, ⟨679, true, (24663/250000)⟩, ⟨567, true, (102379/1000000)⟩, ⟨156, true, (82967/250000)⟩, ⟨158, true, (364093/1000000)⟩, ⟨258, true, (87317/200000)⟩, ⟨123, true, (39591/100000)⟩, ⟨235, true, (450021/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨236, true, (130881/1000000)⟩, ⟨679, true, (24663/250000)⟩, ⟨567, true, (102379/1000000)⟩, ⟨156, true, (82967/250000)⟩, ⟨158, true, (364093/1000000)⟩, ⟨258, true, (87317/200000)⟩, ⟨123, true, (39591/100000)⟩, ⟨234, true, (361569/1000000)⟩, ⟨59, true, (319111/1000000)⟩, ⟨256, true, (74217/500000)⟩, ⟨126, true, (172031/1000000)⟩, ⟨356, true, (42677/250000)⟩, ⟨45, true, (217291/1000000)⟩, ⟨346, true, (13769/100000)⟩, ⟨125, true, (173943/500000)⟩, ⟨248, true, (68147/200000)⟩, ⟨15, true, (345543/1000000)⟩, ⟨39, true, (74721/200000)⟩, ⟨13, true, (379317/1000000)⟩, ⟨148, true, (228479/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (335273/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27, 28, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [27, 13, 49, 0, 60, 56, 12], ⟨56, true, (58121/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [27, 12, 10, 1, 60, 19, 17], ⟨16, true, (24167/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [28, 13, 11, 2, 59, 19, 10], ⟨69, true, (5863/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [28, 43, 13, 3, 10, 47], ⟨346, true, (34423/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [29, 44, 14, 4, 19, 47, 23], ⟨468, true, (6191/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [30, 45, 15, 5, 10, 46, 9], ⟨568, true, (97587/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [29, 39, 44, 28, 24, 22, 58], ⟨17, true, (159553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [30, 40, 45, 29, 13, 21, 54], ⟨127, true, (40473/250000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (40473/250000)⟩, ⟨17, true, (159553/1000000)⟩, ⟨568, true, (97587/500000)⟩, ⟨468, true, (6191/40000)⟩, ⟨346, true, (34423/250000)⟩, ⟨69, true, (5863/31250)⟩, ⟨16, true, (24167/125000)⟩, ⟨56, true, (58121/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [63, 6, 48], ⟨13, true, (47417/125000)⟩⟩, ⟨.polynomial 35, [64, 6, 48], ⟨39, true, (23351/62500)⟩⟩, ⟨.polynomial 37, [63, 3, 45], ⟨15, true, (345553/1000000)⟩⟩, ⟨.polynomial 38, [10, 62, 5], ⟨58, true, (260329/500000)⟩⟩, ⟨.polynomial 0, [12, 61, 8], ⟨234, true, (361573/1000000)⟩⟩, ⟨.polynomial 49, [13, 22, 24], ⟨235, true, (450023/1000000)⟩⟩, ⟨.polynomial 50, [14, 24, 54], ⟨123, true, (49489/125000)⟩⟩, ⟨.polynomial 40, [64, 61, 10], ⟨248, true, (13631/40000)⟩⟩]
def state45 : List Endpoint := [⟨248, true, (13631/40000)⟩, ⟨123, true, (49489/125000)⟩, ⟨235, true, (450023/1000000)⟩, ⟨234, true, (361573/1000000)⟩, ⟨58, true, (260329/500000)⟩, ⟨15, true, (345553/1000000)⟩, ⟨39, true, (23351/62500)⟩, ⟨13, true, (47417/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 48, [64, 8, 51], ⟨125, true, (86973/250000)⟩⟩, ⟨.polynomial 51, [19, 50, 18], ⟨569, true, (294031/1000000)⟩⟩, ⟨.polynomial 45, [60, 69, 21, 72, 58, 6, 46], ⟨356, true, (21339/125000)⟩⟩, ⟨.polynomial 13, [61, 77, 8, 19, 10, 28, 50], ⟨126, true, (4301/25000)⟩⟩, ⟨.polynomial 52, [41, 78, 28, 20, 10, 29, 51], ⟨269, true, (2289/15625)⟩⟩, ⟨.polynomial 14, [66, 1, 58, 21, 63, 70, 41], ⟨256, true, (148437/1000000)⟩⟩, ⟨.polynomial 15, [83, 62, 71, 13, 80, 66, 47], ⟨46, true, (13773/100000)⟩⟩, ⟨.polynomial 20, [79, 55, 12, 61, 14, 56, 47], ⟨79, true, (66557/500000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (66557/500000)⟩, ⟨46, true, (13773/100000)⟩, ⟨256, true, (148437/1000000)⟩, ⟨269, true, (2289/15625)⟩, ⟨126, true, (4301/25000)⟩, ⟨356, true, (21339/125000)⟩, ⟨569, true, (294031/1000000)⟩, ⟨125, true, (86973/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨79, true, (66557/500000)⟩, ⟨46, true, (13773/100000)⟩, ⟨256, true, (148437/1000000)⟩, ⟨269, true, (2289/15625)⟩, ⟨126, true, (4301/25000)⟩, ⟨356, true, (21339/125000)⟩, ⟨569, true, (294031/1000000)⟩, ⟨125, true, (86973/250000)⟩, ⟨248, true, (13631/40000)⟩, ⟨123, true, (49489/125000)⟩, ⟨235, true, (450023/1000000)⟩, ⟨234, true, (361573/1000000)⟩, ⟨15, true, (345553/1000000)⟩, ⟨13, true, (47417/125000)⟩, ⟨17, true, (159553/1000000)⟩, ⟨568, true, (97587/500000)⟩, ⟨468, true, (6191/40000)⟩, ⟨56, true, (58121/250000)⟩, ⟨236, true, (130881/1000000)⟩, ⟨679, true, (24663/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 23, 24, 25, 44, 46, 47, 48, 50, 53, 54, 56, 57, 58, 59, 60, 62, 64, 67, 73, 74, 75, 76, 77, 82, 83, 86] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 53, [10, 27, 7, 32, 9, 28, 23], ⟨279, true, (12667/100000)⟩⟩, ⟨.polynomial 23, [2, 38, 17], ⟨48, true, (77101/200000)⟩⟩, ⟨.polynomial 25, [41, 2, 30], ⟨59, true, (159557/500000)⟩⟩, ⟨.polynomial 27, [21, 5, 8], ⟨235, true, (45003/100000)⟩⟩, ⟨.polynomial 28, [22, 8, 37], ⟨123, true, (395921/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [31, 35, 19, 44, 45, 7, 9], ⟨267, true, (117539/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [31, 21, 43, 23, 48, 2, 42], ⟨236, true, (65441/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [31, 12, 9, 0, 48, 20, 19], ⟨16, true, (193343/1000000)⟩⟩]
def state47 : List Endpoint := [⟨16, true, (193343/1000000)⟩, ⟨236, true, (65441/500000)⟩, ⟨267, true, (117539/1000000)⟩, ⟨123, true, (395921/1000000)⟩, ⟨235, true, (45003/100000)⟩, ⟨59, true, (159557/500000)⟩, ⟨48, true, (77101/200000)⟩, ⟨279, true, (12667/100000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 36, 40, 29, 21, 20, 46], ⟨17, true, (159557/1000000)⟩⟩]
def state48 : List Endpoint := [⟨17, true, (159557/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-47417/125000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-77101/200000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-159557/500000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-361573/1000000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-45003/100000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-395921/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-13631/40000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-65441/500000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-193343/1000000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-2289/15625),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-159557/1000000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-12667/100000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-117539/1000000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-294031/1000000),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2]),(-1,[4])]
def factor37 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor40 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-24663/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (47417/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((47417/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (77101/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((77101/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (159557/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((159557/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (361573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((361573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (45003/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((45003/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (395921/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((395921/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (13631/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((13631/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (65441/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((65441/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (193343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((193343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (2289/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((2289/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (159557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((159557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (12667/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((12667/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (117539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((117539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := (p.lower_separation p.lowerP).1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (294031/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((294031/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (24663/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((24663/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((25333/200000),(86711/500000)), ((33839/250000),(210083/1000000)), ((820297/1000000),(34301/40000)), ((333487/500000),(733219/1000000)), ((333487/500000),(858407/1000000)), ((188469/250000),(813741/1000000)), ((1947/4000),(514027/1000000)), ((220617/1000000),(243393/1000000)), ((297923/1000000),(151561/250000)), ((197911/250000),(851791/1000000)), ((455521/500000),1), ((128621/1000000),(175413/1000000)), ((33839/250000),(96529/200000)), ((43771/50000),1)]

def box0 : Box := [((31/251),(443707/1000000)), ((31/251),(85293/200000)), ((536027/1000000),(220/251)), ((50901/100000),(220/251)), ((529671/1000000),(220/251)), ((556293/1000000),(220/251)), ((236479/1000000),(161721/250000)), ((31/251),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((702049/1000000),1), ((31/251),(49099/100000)), ((31/251),(256207/500000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(443707/1000000)⟩, ⟨0,5,true,(556293/1000000)⟩, ⟨1,3,true,(50901/100000)⟩, ⟨1,11,false,(49099/100000)⟩, ⟨2,12,false,(256207/500000)⟩, ⟨3,1,false,(463973/1000000)⟩, ⟨3,2,true,(536027/1000000)⟩, ⟨4,1,false,(85293/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(443707/1000000)), ((31/251),(84957/200000)), ((115043/200000),(220/251)), ((512299/1000000),(842633/1000000)), ((529671/1000000),(220/251)), ((556293/1000000),(220/251)), ((236479/1000000),(161721/250000)), ((31/251),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((29647/40000),1), ((31/251),(487701/1000000)), ((31/251),(256207/500000)), ((724919/1000000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(114707/200000)⟩, ⟨5,1,false,(84957/200000)⟩, ⟨5,2,true,(115043/200000)⟩, ⟨6,3,true,(512299/1000000)⟩, ⟨6,11,false,(487701/1000000)⟩, ⟨7,10,true,(29647/40000)⟩, ⟨8,3,false,(842633/1000000)⟩, ⟨9,13,true,(724919/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(443707/1000000)), ((31/251),(84957/200000)), ((115043/200000),(220/251)), ((512299/1000000),(842633/1000000)), ((529671/1000000),(220/251)), ((556293/1000000),(220/251)), ((139883/500000),(298287/500000)), ((21727/125000),(513623/1000000)), ((235247/1000000),(161721/250000)), ((69323/125000),(220/251)), ((29647/40000),1), ((31/251),(487701/1000000)), ((31/251),(256207/500000)), ((724919/1000000),1)]
def cutGroup2 : List Cut := [⟨10,7,true,(21727/125000)⟩, ⟨11,6,true,(256767/1000000)⟩, ⟨12,6,false,(298287/500000)⟩, ⟨12,7,false,(513623/1000000)⟩, ⟨13,6,true,(270001/1000000)⟩, ⟨14,8,true,(105949/500000)⟩, ⟨15,8,true,(235247/1000000)⟩, ⟨16,6,true,(139883/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(443707/1000000)), ((31/251),(4821/15625)), ((115043/200000),(870677/1000000)), ((298863/500000),(842633/1000000)), ((529671/1000000),(220/251)), ((298863/500000),(220/251)), ((459079/1000000),(298287/500000)), ((43301/200000),(21793/62500)), ((235247/1000000),(161721/250000)), ((620833/1000000),(220/251)), ((29647/40000),1), ((31/251),(487701/1000000)), ((31/251),(256207/500000)), ((724919/1000000),1)]
def cutGroup3 : List Cut := [⟨17,9,true,(620833/1000000)⟩, ⟨18,7,true,(43301/200000)⟩, ⟨19,1,false,(4821/15625)⟩, ⟨19,3,true,(298863/500000)⟩, ⟨19,6,true,(459079/1000000)⟩, ⟨19,7,false,(21793/62500)⟩, ⟨20,5,true,(298863/500000)⟩, ⟨21,2,false,(870677/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((7781/62500),(443707/1000000)), ((123829/1000000),(4821/15625)), ((83911/125000),(870677/1000000)), ((298863/500000),(842633/1000000)), ((298863/500000),(870677/1000000)), ((298863/500000),(875531/1000000)), ((459079/1000000),(298287/500000)), ((43301/200000),(21793/62500)), ((235247/1000000),(161721/250000)), ((620833/1000000),(220/251)), ((29647/40000),1), ((31/251),(487701/1000000)), ((61833/500000),(256207/500000)), ((724919/1000000),1)]
def cutGroup4 : List Cut := [⟨22,4,false,(870677/1000000)⟩, ⟨23,5,false,(875531/1000000)⟩, ⟨24,12,true,(61833/500000)⟩, ⟨25,1,true,(61833/500000)⟩, ⟨26,2,true,(83911/125000)⟩, ⟨27,4,true,(298863/500000)⟩, ⟨28,0,true,(7781/62500)⟩, ⟨29,1,true,(123829/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((7781/62500),(109963/250000)), ((123829/1000000),(4821/15625)), ((83911/125000),(435247/500000)), ((298863/500000),(842633/1000000)), ((298863/500000),(870677/1000000)), ((298863/500000),(875531/1000000)), ((459079/1000000),(298287/500000)), ((43301/200000),(21793/62500)), ((235247/1000000),(161721/250000)), ((620833/1000000),(220/251)), ((103779/125000),1), ((124523/1000000),(453697/1000000)), ((123829/1000000),(253093/500000)), ((724919/1000000),1)]
def cutGroup5 : List Cut := [⟨0,0,false,(109963/250000)⟩, ⟨1,11,false,(57141/125000)⟩, ⟨2,12,false,(253093/500000)⟩, ⟨30,12,true,(123829/1000000)⟩, ⟨31,11,true,(124523/1000000)⟩, ⟨6,11,false,(453697/1000000)⟩, ⟨7,2,false,(435247/500000)⟩, ⟨7,10,true,(103779/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((7781/62500),(109963/250000)), ((123829/1000000),(4821/15625)), ((375519/500000),(435247/500000)), ((298863/500000),(156273/200000)), ((298863/500000),(870677/1000000)), ((342071/500000),(875477/1000000)), ((459079/1000000),(274497/500000)), ((43301/200000),(61387/200000)), ((235247/1000000),(161721/250000)), ((620833/1000000),(220/251)), ((103779/125000),1), ((124523/1000000),(453697/1000000)), ((123829/1000000),(123849/250000)), ((761751/1000000),1)]
def cutGroup6 : List Cut := [⟨8,3,false,(156273/200000)⟩, ⟨9,5,false,(875477/1000000)⟩, ⟨9,13,true,(761751/1000000)⟩, ⟨32,12,false,(123849/250000)⟩, ⟨12,2,true,(375519/500000)⟩, ⟨12,5,true,(342071/500000)⟩, ⟨12,6,false,(274497/500000)⟩, ⟨12,7,false,(61387/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((7781/62500),(166167/500000)), ((123829/1000000),(4821/15625)), ((375519/500000),(435247/500000)), ((298863/500000),(156273/200000)), ((298863/500000),(870677/1000000)), ((342071/500000),(875477/1000000)), ((459079/1000000),(274497/500000)), ((54377/250000),(61387/200000)), ((250499/1000000),(158889/250000)), ((18031/25000),(217597/250000)), ((103779/125000),1), ((124523/1000000),(319319/1000000)), ((123829/1000000),(123849/250000)), ((761751/1000000),1)]
def cutGroup7 : List Cut := [⟨33,9,false,(875477/1000000)⟩, ⟨34,9,false,(217597/250000)⟩, ⟨15,8,true,(250499/1000000)⟩, ⟨17,9,true,(18031/25000)⟩, ⟨35,8,false,(158889/250000)⟩, ⟨18,0,false,(166167/500000)⟩, ⟨18,7,true,(54377/250000)⟩, ⟨18,11,false,(319319/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124553/1000000),(166167/500000)), ((123829/1000000),(210083/1000000)), ((375519/500000),(858407/1000000)), ((333487/500000),(156273/200000)), ((298863/500000),(435247/500000)), ((342071/500000),(875477/1000000)), ((1947/4000),(274497/500000)), ((54377/250000),(273017/1000000)), ((250499/1000000),(158889/250000)), ((18031/25000),(217597/250000)), ((103779/125000),1), ((124553/1000000),(319319/1000000)), ((123829/1000000),(123849/250000)), ((761751/1000000),1)]
def cutGroup8 : List Cut := [⟨19,1,false,(210083/1000000)⟩, ⟨19,3,true,(333487/500000)⟩, ⟨19,6,true,(1947/4000)⟩, ⟨19,7,false,(273017/1000000)⟩, ⟨36,4,false,(435247/500000)⟩, ⟨37,0,true,(124553/1000000)⟩, ⟨38,11,true,(124553/1000000)⟩, ⟨21,2,false,(858407/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124553/1000000),(166167/500000)), ((124191/1000000),(210083/1000000)), ((375519/500000),(858407/1000000)), ((333487/500000),(156273/200000)), ((333487/500000),(858407/1000000)), ((342071/500000),(813741/1000000)), ((1947/4000),(274497/500000)), ((54377/250000),(273017/1000000)), ((250499/1000000),(158889/250000)), ((18031/25000),(217597/250000)), ((103779/125000),1), ((124553/1000000),(319319/1000000)), ((124191/1000000),(24177/50000)), ((433887/500000),1)]
def cutGroup9 : List Cut := [⟨22,4,false,(858407/1000000)⟩, ⟨23,5,false,(873397/1000000)⟩, ⟨24,12,true,(124191/1000000)⟩, ⟨25,1,true,(124191/1000000)⟩, ⟨27,4,true,(333487/500000)⟩, ⟨39,5,false,(813741/1000000)⟩, ⟨39,12,false,(24177/50000)⟩, ⟨39,13,true,(433887/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((25333/200000),(166167/500000)), ((33839/250000),(210083/1000000)), ((375519/500000),(34301/40000)), ((333487/500000),(733219/1000000)), ((333487/500000),(858407/1000000)), ((342071/500000),(813741/1000000)), ((1947/4000),(274497/500000)), ((54377/250000),(273017/1000000)), ((250499/1000000),(158889/250000)), ((18031/25000),(217597/250000)), ((455521/500000),1), ((128621/1000000),(319319/1000000)), ((33839/250000),(96529/200000)), ((433887/500000),1)]
def cutGroup10 : List Cut := [⟨28,0,true,(25333/200000)⟩, ⟨29,1,true,(33839/250000)⟩, ⟨30,12,true,(33839/250000)⟩, ⟨31,11,true,(128621/1000000)⟩, ⟨7,2,false,(34301/40000)⟩, ⟨7,10,true,(455521/500000)⟩, ⟨8,3,false,(733219/1000000)⟩, ⟨32,12,false,(96529/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((25333/200000),(166167/500000)), ((33839/250000),(210083/1000000)), ((820297/1000000),(34301/40000)), ((333487/500000),(733219/1000000)), ((333487/500000),(858407/1000000)), ((188469/250000),(813741/1000000)), ((1947/4000),(514027/1000000)), ((54377/250000),(243393/1000000)), ((131013/500000),(158889/250000)), ((18031/25000),(851791/1000000)), ((455521/500000),1), ((128621/1000000),(319319/1000000)), ((33839/250000),(96529/200000)), ((43771/50000),1)]
def cutGroup11 : List Cut := [⟨12,2,true,(820297/1000000)⟩, ⟨12,5,true,(188469/250000)⟩, ⟨12,6,false,(514027/1000000)⟩, ⟨12,7,false,(243393/1000000)⟩, ⟨40,8,true,(25961/100000)⟩, ⟨40,13,true,(43771/50000)⟩, ⟨34,9,false,(851791/1000000)⟩, ⟨15,8,true,(131013/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨41,8,true,(297923/1000000)⟩, ⟨17,9,true,(197911/250000)⟩, ⟨35,8,false,(151561/250000)⟩, ⟨18,0,false,(86711/500000)⟩, ⟨18,7,true,(220617/1000000)⟩, ⟨18,11,false,(175413/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor19.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor19 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  exact coordinate_false p hbox hs hstate48


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmmp
