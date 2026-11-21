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

/-! The scalar contradiction of the BC/FS route BoundsRmmppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmmpm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨459, false, (1298235891/2761000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1298235891/2761000000))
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
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 true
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [[(1,[14, 578]), (-1,[148, 57]), (-1,[18, 457]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 39, 34], ⟨356, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [51, 28, 49, 30, 14], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 2, [31, 28, 30, 29, 1], ⟨138, true, (102133/1000000)⟩⟩, ⟨.polynomial 3, [34, 26, 33, 28, 5], ⟨148, true, (7083/50000)⟩⟩, ⟨.polynomial 4, [54, 24, 47, 33, 14], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 5, [36, 26, 32, 30, 6], ⟨146, true, (168839/1000000)⟩⟩, ⟨.polynomial 6, [37, 46, 0, 53, 33, 51, 15], ⟨346, true, (13667/125000)⟩⟩, ⟨.polynomial 7, [56, 41, 34, 60, 55, 42, 14], ⟨16, true, (97733/1000000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (97733/1000000)⟩, ⟨346, true, (13667/125000)⟩, ⟨146, true, (168839/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (7083/50000)⟩, ⟨138, true, (102133/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨356, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [37, 59, 52, 47, 57, 42, 22], ⟨126, true, (57703/500000)⟩⟩, ⟨.polynomial 9, [62, 36, 43, 58, 60, 38, 15], ⟨56, true, (69211/500000)⟩⟩, ⟨.polynomial 10, [56, 7, 50, 41, 55, 37, 23], ⟨468, true, (115343/1000000)⟩⟩, ⟨.polynomial 11, [1, 8, 51, 40, 53, 38, 24], ⟨568, true, (135371/1000000)⟩⟩, ⟨.polynomial 12, [49, 39, 46, 43, 48, 41, 18], ⟨456, true, (175587/1000000)⟩⟩, ⟨.polynomial 13, [61, 5, 40], ⟨13, true, (283733/1000000)⟩⟩, ⟨.polynomial 14, [60, 54, 3], ⟨48, true, (301343/1000000)⟩⟩, ⟨.polynomial 15, [54, 6, 42], ⟨123, true, (150703/500000)⟩⟩]
def state1 : List Endpoint := [⟨123, true, (150703/500000)⟩, ⟨48, true, (301343/1000000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨456, true, (175587/1000000)⟩, ⟨568, true, (135371/1000000)⟩, ⟨468, true, (115343/1000000)⟩, ⟨56, true, (69211/500000)⟩, ⟨126, true, (57703/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 50, 3], ⟨245, true, (361587/1000000)⟩⟩, ⟨.polynomial 17, [51, 50, 5], ⟨258, true, (321371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [33, 11, 64, 66, 62, 47, 43], ⟨156, true, (307211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [34, 12, 65, 67, 62, 14, 43], ⟨567, true, (99333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [33, 47, 12, 68, 5, 50, 16], ⟨468, true, (64607/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [30, 38, 61, 13, 76, 5, 59], ⟨236, true, (118739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [29, 20, 56, 0, 74, 8, 66], ⟨16, true, (145887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [29, 50, 14, 1, 6, 55, 48], ⟨456, true, (185029/1000000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (185029/1000000)⟩, ⟨16, true, (145887/1000000)⟩, ⟨236, true, (118739/1000000)⟩, ⟨468, true, (64607/500000)⟩, ⟨567, true, (99333/1000000)⟩, ⟨156, true, (307211/1000000)⟩, ⟨258, true, (321371/1000000)⟩, ⟨245, true, (361587/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [30, 51, 15, 2, 6, 52, 43], ⟨568, true, (158643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [30, 1, 59, 61, 32, 57], ⟨356, false, (533363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,9, true⟩, [31, 2, 60, 62, 29, 26], ⟨569, false, (122677/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [31, 21, 18, 63, 65, 57, 24], ⟨368, true, (93969/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 44, 46, 8, 72, 5, 69], ⟨17, true, (129219/1000000)⟩⟩, ⟨.polynomial 18, [83, 34], ⟨25, true, (87459/500000)⟩⟩, ⟨.polynomial 19, [15, 39], ⟨148, true, (178663/1000000)⟩⟩, ⟨.polynomial 20, [79, 8, 58], ⟨13, true, (331887/1000000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (331887/1000000)⟩, ⟨148, true, (178663/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨17, true, (129219/1000000)⟩, ⟨368, true, (93969/1000000)⟩, ⟨569, false, (122677/200000)⟩, ⟨356, false, (533363/1000000)⟩, ⟨568, true, (158643/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨13, true, (331887/1000000)⟩, ⟨148, true, (178663/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨17, true, (129219/1000000)⟩, ⟨368, true, (93969/1000000)⟩, ⟨569, false, (122677/200000)⟩, ⟨356, false, (533363/1000000)⟩, ⟨568, true, (158643/1000000)⟩, ⟨456, true, (185029/1000000)⟩, ⟨16, true, (145887/1000000)⟩, ⟨236, true, (118739/1000000)⟩, ⟨468, true, (64607/500000)⟩, ⟨567, true, (99333/1000000)⟩, ⟨156, true, (307211/1000000)⟩, ⟨56, true, (69211/500000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22, 33, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 72, 73, 75, 78, 79, 80, 83, 84, 86, 87] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [48, 45, 11], ⟨48, true, (157607/500000)⟩⟩, ⟨.polynomial 22, [48, 4, 31], ⟨15, true, (315219/1000000)⟩⟩, ⟨.polynomial 23, [16, 47, 9], ⟨58, true, (78013/200000)⟩⟩, ⟨.polynomial 24, [12, 48, 31], ⟨18, true, (331887/1000000)⟩⟩, ⟨.polynomial 25, [47, 45, 12], ⟨245, true, (371029/1000000)⟩⟩, ⟨.polynomial 26, [46, 45, 12], ⟨258, true, (344643/1000000)⟩⟩, ⟨.polynomial 27, [18, 35, 33], ⟨569, true, (285333/1000000)⟩⟩, ⟨.polynomial 2, [44, 11, 43, 42, 13], ⟨138, true, (54767/500000)⟩⟩]
def state4 : List Endpoint := [⟨138, true, (54767/500000)⟩, ⟨569, true, (285333/1000000)⟩, ⟨258, true, (344643/1000000)⟩, ⟨245, true, (371029/1000000)⟩, ⟨18, true, (331887/1000000)⟩, ⟨58, true, (78013/200000)⟩, ⟨15, true, (315219/1000000)⟩, ⟨48, true, (157607/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 5, [47, 21, 43, 42, 23], ⟨146, true, (182917/1000000)⟩⟩, ⟨.polynomial 6, [48, 54, 0, 58, 44, 8, 29], ⟨346, true, (115547/1000000)⟩⟩, ⟨.polynomial 28, [47, 55, 23, 59, 45, 7, 30], ⟨356, true, (151537/1000000)⟩⟩, ⟨.polynomial 29, [46, 5, 15, 53, 3, 52, 29], ⟨168, true, (49177/500000)⟩⟩, ⟨.polynomial 8, [49, 63, 10, 22, 12, 53, 37], ⟨126, true, (67059/500000)⟩⟩, ⟨.polynomial 9, [15, 48, 54, 13, 64, 50, 30], ⟨56, true, (146051/1000000)⟩⟩, ⟨.polynomial 12, [9, 49, 55, 53, 57, 51, 31], ⟨456, true, (37711/200000)⟩⟩, ⟨.polynomial 30, [16, 62, 11, 48, 14, 45, 37], ⟨578, true, (25497/250000)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (25497/250000)⟩, ⟨456, true, (37711/200000)⟩, ⟨56, true, (146051/1000000)⟩, ⟨126, true, (67059/500000)⟩, ⟨168, true, (49177/500000)⟩, ⟨356, true, (151537/1000000)⟩, ⟨346, true, (115547/1000000)⟩, ⟨146, true, (182917/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [48, 19, 13, 47, 15, 46, 39], ⟨178, true, (4499/40000)⟩⟩, ⟨.polynomial 15, [27, 4, 52], ⟨123, true, (345857/1000000)⟩⟩, ⟨.polynomial 16, [61, 59, 3], ⟨245, true, (74911/200000)⟩⟩, ⟨.polynomial 32, [49, 3, 2], ⟨158, true, (307463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [46, 10, 68, 70, 18, 57, 54], ⟨156, true, (78069/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [45, 56, 30, 71, 20, 59, 22], ⟨468, true, (136383/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [42, 10, 67, 31, 76, 4, 66], ⟨236, true, (124229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [41, 12, 64, 0, 75, 23, 21], ⟨16, true, (79583/500000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (79583/500000)⟩, ⟨236, true, (124229/1000000)⟩, ⟨468, true, (136383/1000000)⟩, ⟨156, true, (78069/250000)⟩, ⟨158, true, (307463/1000000)⟩, ⟨245, true, (74911/200000)⟩, ⟨123, true, (345857/1000000)⟩, ⟨178, true, (4499/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [41, 59, 11, 1, 18, 60, 4], ⟨568, true, (168827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 16, 12, 68, 69, 63, 17], ⟨368, true, (47377/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [31, 53, 55, 38, 24, 2, 72], ⟨17, true, (34181/250000)⟩⟩, ⟨.polynomial 19, [26, 47], ⟨148, true, (186887/1000000)⟩⟩, ⟨.polynomial 20, [78, 4, 63], ⟨13, true, (172583/500000)⟩⟩, ⟨.polynomial 21, [77, 74, 7], ⟨48, true, (322383/1000000)⟩⟩, ⟨.polynomial 22, [77, 3, 60], ⟨15, true, (80681/250000)⟩⟩, ⟨.polynomial 23, [17, 76, 6], ⟨58, true, (203939/500000)⟩⟩]
def state7 : List Endpoint := [⟨58, true, (203939/500000)⟩, ⟨15, true, (80681/250000)⟩, ⟨48, true, (322383/1000000)⟩, ⟨13, true, (172583/500000)⟩, ⟨148, true, (186887/1000000)⟩, ⟨17, true, (34181/250000)⟩, ⟨368, true, (47377/500000)⟩, ⟨568, true, (168827/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 24, [8, 77, 20], ⟨18, true, (8763/25000)⟩⟩, ⟨.polynomial 33, [10, 20, 68], ⟨123, true, (351347/1000000)⟩⟩, ⟨.polynomial 26, [75, 74, 9], ⟨258, true, (354827/1000000)⟩⟩, ⟨.polynomial 34, [1, 73, 79, 74, 54], ⟨138, true, (22229/200000)⟩⟩, ⟨.polynomial 35, [7, 70, 5, 75, 51], ⟨14, true, (270927/1000000)⟩⟩, ⟨.polynomial 5, [76, 16, 72, 71, 52], ⟨146, true, (37089/200000)⟩⟩, ⟨.polynomial 6, [77, 83, 0, 87, 73, 8, 58], ⟨346, true, (23349/200000)⟩⟩, ⟨.polynomial 28, [76, 84, 18, 88, 74, 7, 59], ⟨356, true, (154363/1000000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (154363/1000000)⟩, ⟨346, true, (23349/200000)⟩, ⟨146, true, (37089/200000)⟩, ⟨14, true, (270927/1000000)⟩, ⟨138, true, (22229/200000)⟩, ⟨258, true, (354827/1000000)⟩, ⟨123, true, (351347/1000000)⟩, ⟨18, true, (8763/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨356, true, (154363/1000000)⟩, ⟨346, true, (23349/200000)⟩, ⟨146, true, (37089/200000)⟩, ⟨14, true, (270927/1000000)⟩, ⟨138, true, (22229/200000)⟩, ⟨258, true, (354827/1000000)⟩, ⟨18, true, (8763/25000)⟩, ⟨58, true, (203939/500000)⟩, ⟨15, true, (80681/250000)⟩, ⟨48, true, (322383/1000000)⟩, ⟨13, true, (172583/500000)⟩, ⟨148, true, (186887/1000000)⟩, ⟨17, true, (34181/250000)⟩, ⟨368, true, (47377/500000)⟩, ⟨16, true, (79583/500000)⟩, ⟨236, true, (124229/1000000)⟩, ⟨156, true, (78069/250000)⟩, ⟨245, true, (74911/200000)⟩, ⟨569, true, (285333/1000000)⟩, ⟨569, false, (122677/200000)⟩, ⟨567, true, (99333/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 33, 45, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 29, [40, 5, 13, 47, 4, 46, 24], ⟨168, true, (25041/250000)⟩⟩, ⟨.polynomial 8, [43, 57, 9, 16, 11, 47, 32], ⟨126, true, (27713/200000)⟩⟩, ⟨.polynomial 12, [19, 42, 48, 46, 50, 44, 25], ⟨456, true, (47263/250000)⟩⟩, ⟨.polynomial 36, [61, 19, 6, 49, 60, 0, 25], ⟨56, true, (148207/1000000)⟩⟩, ⟨.polynomial 30, [15, 56, 10, 42, 13, 39, 32], ⟨578, true, (10619/100000)⟩⟩, ⟨.polynomial 31, [42, 17, 12, 41, 14, 40, 34], ⟨178, true, (58427/500000)⟩⟩, ⟨.polynomial 15, [21, 4, 46], ⟨123, true, (177897/500000)⟩⟩, ⟨.polynomial 16, [55, 53, 4], ⟨245, true, (93763/250000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (93763/250000)⟩, ⟨123, true, (177897/500000)⟩, ⟨178, true, (58427/500000)⟩, ⟨578, true, (10619/100000)⟩, ⟨56, true, (148207/1000000)⟩, ⟨456, true, (47263/250000)⟩, ⟨126, true, (27713/200000)⟩, ⟨168, true, (25041/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 32, [43, 3, 2], ⟨158, true, (79011/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [41, 10, 62, 64, 17, 51, 48], ⟨156, true, (313389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [40, 50, 24, 65, 19, 53, 21], ⟨468, true, (17319/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 10, 61, 25, 70, 4, 60], ⟨236, true, (125457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [36, 12, 58, 0, 69, 22, 20], ⟨16, true, (162419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [36, 53, 11, 1, 18, 54, 4], ⟨568, true, (43073/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [36, 16, 12, 62, 63, 57, 18], ⟨368, true, (3797/40000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [34, 48, 49, 35, 23, 2, 66], ⟨17, true, (27671/200000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (27671/200000)⟩, ⟨368, true, (3797/40000)⟩, ⟨568, true, (43073/250000)⟩, ⟨16, true, (162419/1000000)⟩, ⟨236, true, (125457/1000000)⟩, ⟨468, true, (17319/125000)⟩, ⟨156, true, (313389/1000000)⟩, ⟨158, true, (79011/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [25, 42], ⟨148, true, (95569/500000)⟩⟩, ⟨.polynomial 20, [72, 4, 57], ⟨13, true, (348419/1000000)⟩⟩, ⟨.polynomial 21, [71, 68, 7], ⟨48, true, (40569/125000)⟩⟩, ⟨.polynomial 22, [71, 3, 54], ⟨15, true, (64871/200000)⟩⟩, ⟨.polynomial 23, [16, 70, 6], ⟨58, true, (413499/1000000)⟩⟩, ⟨.polynomial 24, [8, 71, 20], ⟨18, true, (355583/1000000)⟩⟩, ⟨.polynomial 33, [10, 20, 62], ⟨123, true, (178511/500000)⟩⟩, ⟨.polynomial 26, [69, 68, 9], ⟨258, true, (89573/250000)⟩⟩]
def state11 : List Endpoint := [⟨258, true, (89573/250000)⟩, ⟨123, true, (178511/500000)⟩, ⟨18, true, (355583/1000000)⟩, ⟨58, true, (413499/1000000)⟩, ⟨15, true, (64871/200000)⟩, ⟨48, true, (40569/125000)⟩, ⟨13, true, (348419/1000000)⟩, ⟨148, true, (95569/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 34, [1, 67, 73, 68, 49], ⟨138, true, (22389/200000)⟩⟩, ⟨.polynomial 35, [7, 64, 5, 69, 46], ⟨14, true, (272777/1000000)⟩⟩, ⟨.polynomial 5, [70, 16, 66, 65, 47], ⟨146, true, (186001/1000000)⟩⟩, ⟨.polynomial 6, [71, 77, 0, 81, 67, 8, 53], ⟨346, true, (117081/1000000)⟩⟩, ⟨.polynomial 28, [70, 78, 18, 82, 68, 7, 54], ⟨356, true, (31039/200000)⟩⟩, ⟨.polynomial 29, [69, 5, 14, 76, 4, 75, 53], ⟨168, true, (3149/31250)⟩⟩, ⟨.polynomial 8, [72, 86, 10, 18, 12, 76, 61], ⟨126, true, (27919/200000)⟩⟩, ⟨.polynomial 12, [23, 71, 77, 75, 79, 73, 54], ⟨456, true, (94561/500000)⟩⟩]
def state12 : List Endpoint := [⟨456, true, (94561/500000)⟩, ⟨126, true, (27919/200000)⟩, ⟨168, true, (3149/31250)⟩, ⟨356, true, (31039/200000)⟩, ⟨346, true, (117081/1000000)⟩, ⟨146, true, (186001/1000000)⟩, ⟨14, true, (272777/1000000)⟩, ⟨138, true, (22389/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [90, 22, 6, 78, 89, 0, 54], ⟨56, true, (29753/200000)⟩⟩, ⟨.polynomial 30, [16, 85, 11, 71, 14, 68, 61], ⟨578, true, (107609/1000000)⟩⟩, ⟨.polynomial 31, [71, 18, 13, 70, 15, 69, 63], ⟨178, true, (29531/250000)⟩⟩, ⟨.polynomial 15, [23, 4, 75], ⟨123, true, (89513/250000)⟩⟩, ⟨.polynomial 16, [84, 82, 4], ⟨245, true, (187561/500000)⟩⟩, ⟨.polynomial 32, [72, 3, 2], ⟨158, true, (318733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 10, 91, 93, 18, 80, 77], ⟨156, true, (156819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 79, 26, 94, 20, 82, 22], ⟨468, true, (139457/1000000)⟩⟩]
def state13 : List Endpoint := [⟨468, true, (139457/1000000)⟩, ⟨156, true, (156819/500000)⟩, ⟨158, true, (318733/1000000)⟩, ⟨245, true, (187561/500000)⟩, ⟨123, true, (89513/250000)⟩, ⟨178, true, (29531/250000)⟩, ⟨578, true, (107609/1000000)⟩, ⟨56, true, (29753/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨468, true, (139457/1000000)⟩, ⟨156, true, (156819/500000)⟩, ⟨158, true, (318733/1000000)⟩, ⟨245, true, (187561/500000)⟩, ⟨123, true, (89513/250000)⟩, ⟨56, true, (29753/200000)⟩, ⟨126, true, (27919/200000)⟩, ⟨168, true, (3149/31250)⟩, ⟨356, true, (31039/200000)⟩, ⟨146, true, (186001/1000000)⟩, ⟨138, true, (22389/200000)⟩, ⟨258, true, (89573/250000)⟩, ⟨15, true, (64871/200000)⟩, ⟨48, true, (40569/125000)⟩, ⟨13, true, (348419/1000000)⟩, ⟨16, true, (162419/1000000)⟩, ⟨569, true, (285333/1000000)⟩, ⟨569, false, (122677/200000)⟩, ⟨567, true, (99333/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 7, 9, 10, 11, 13, 15, 16, 20, 21, 22, 27, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [24, 7, 48, 15, 57, 4, 47], ⟨236, true, (15717/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [23, 9, 45, 0, 56, 15, 13], ⟨16, true, (81589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [23, 40, 8, 1, 13, 41, 4], ⟨568, true, (173387/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [23, 12, 9, 49, 50, 44, 13], ⟨368, true, (9501/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [21, 35, 36, 22, 16, 2, 53], ⟨17, true, (138717/1000000)⟩⟩, ⟨.polynomial 19, [18, 29], ⟨148, true, (24053/125000)⟩⟩, ⟨.polynomial 20, [59, 4, 44], ⟨13, true, (174589/500000)⟩⟩, ⟨.polynomial 21, [58, 55, 7], ⟨48, true, (325457/1000000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (325457/1000000)⟩, ⟨13, true, (174589/500000)⟩, ⟨148, true, (24053/125000)⟩, ⟨17, true, (138717/1000000)⟩, ⟨368, true, (9501/100000)⟩, ⟨568, true, (173387/1000000)⟩, ⟨16, true, (81589/500000)⟩, ⟨236, true, (15717/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [58, 3, 41], ⟨15, true, (324717/1000000)⟩⟩, ⟨.polynomial 23, [14, 57, 6], ⟨58, true, (25947/62500)⟩⟩, ⟨.polynomial 24, [8, 58, 17], ⟨18, true, (178473/500000)⟩⟩, ⟨.polynomial 33, [10, 17, 49], ⟨123, true, (358331/1000000)⟩⟩, ⟨.polynomial 26, [56, 55, 9], ⟨258, true, (359387/1000000)⟩⟩, ⟨.polynomial 34, [1, 54, 60, 55, 36], ⟨138, true, (112129/1000000)⟩⟩, ⟨.polynomial 35, [7, 51, 5, 56, 33], ⟨14, true, (273199/1000000)⟩⟩, ⟨.polynomial 5, [57, 16, 53, 52, 34], ⟨146, true, (1489/8000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (1489/8000)⟩, ⟨14, true, (273199/1000000)⟩, ⟨138, true, (112129/1000000)⟩, ⟨258, true, (359387/1000000)⟩, ⟨123, true, (358331/1000000)⟩, ⟨18, true, (178473/500000)⟩, ⟨58, true, (25947/62500)⟩, ⟨15, true, (324717/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [58, 64, 0, 68, 54, 8, 40], ⟨346, true, (14651/125000)⟩⟩, ⟨.polynomial 28, [57, 65, 18, 69, 55, 7, 41], ⟨356, true, (155429/1000000)⟩⟩, ⟨.polynomial 29, [56, 5, 14, 63, 4, 62, 40], ⟨168, true, (25241/250000)⟩⟩, ⟨.polynomial 8, [59, 73, 10, 18, 12, 63, 48], ⟨126, true, (139831/1000000)⟩⟩, ⟨.polynomial 12, [23, 58, 64, 62, 66, 60, 41], ⟨456, true, (47283/250000)⟩⟩, ⟨.polynomial 36, [77, 22, 6, 65, 76, 0, 41], ⟨56, true, (14889/100000)⟩⟩, ⟨.polynomial 30, [16, 72, 11, 58, 14, 55, 48], ⟨578, true, (6753/62500)⟩⟩, ⟨.polynomial 31, [58, 18, 13, 57, 15, 56, 50], ⟨178, true, (118517/1000000)⟩⟩]
def state16 : List Endpoint := [⟨178, true, (118517/1000000)⟩, ⟨578, true, (6753/62500)⟩, ⟨56, true, (14889/100000)⟩, ⟨456, true, (47283/250000)⟩, ⟨126, true, (139831/1000000)⟩, ⟨168, true, (25241/250000)⟩, ⟨356, true, (155429/1000000)⟩, ⟨346, true, (14651/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [23, 4, 62], ⟨123, true, (358567/1000000)⟩⟩, ⟨.polynomial 16, [71, 69, 4], ⟨245, true, (93783/250000)⟩⟩, ⟨.polynomial 32, [59, 3, 2], ⟨158, true, (63913/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [57, 10, 78, 80, 18, 67, 64], ⟨156, true, (9803/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [56, 66, 26, 81, 20, 69, 22], ⟨468, true, (27953/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [53, 10, 77, 27, 86, 4, 76], ⟨236, true, (125799/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 12, 74, 0, 85, 23, 21], ⟨16, true, (20419/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 69, 11, 1, 18, 70, 4], ⟨568, true, (173721/1000000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (173721/1000000)⟩, ⟨16, true, (20419/125000)⟩, ⟨236, true, (125799/1000000)⟩, ⟨468, true, (27953/200000)⟩, ⟨156, true, (9803/31250)⟩, ⟨158, true, (63913/200000)⟩, ⟨245, true, (93783/250000)⟩, ⟨123, true, (358567/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨568, true, (173721/1000000)⟩, ⟨16, true, (20419/125000)⟩, ⟨236, true, (125799/1000000)⟩, ⟨468, true, (27953/200000)⟩, ⟨156, true, (9803/31250)⟩, ⟨245, true, (93783/250000)⟩, ⟨56, true, (14889/100000)⟩, ⟨126, true, (139831/1000000)⟩, ⟨168, true, (25241/250000)⟩, ⟨146, true, (1489/8000)⟩, ⟨138, true, (112129/1000000)⟩, ⟨15, true, (324717/1000000)⟩, ⟨48, true, (325457/1000000)⟩, ⟨569, true, (285333/1000000)⟩, ⟨569, false, (122677/200000)⟩, ⟨567, true, (99333/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 10, 12, 13, 16, 18, 23, 24, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [17, 9, 7, 43, 44, 38, 10], ⟨368, true, (95029/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [15, 29, 30, 16, 12, 2, 47], ⟨17, true, (69399/500000)⟩⟩, ⟨.polynomial 19, [14, 23], ⟨148, true, (603/3125)⟩⟩, ⟨.polynomial 20, [53, 4, 38], ⟨13, true, (43669/125000)⟩⟩, ⟨.polynomial 21, [52, 49, 7], ⟨48, true, (65153/200000)⟩⟩, ⟨.polynomial 22, [52, 3, 35], ⟨15, true, (162399/500000)⟩⟩, ⟨.polynomial 23, [12, 51, 6], ⟨58, true, (415611/1000000)⟩⟩, ⟨.polynomial 24, [8, 52, 15], ⟨18, true, (89329/250000)⟩⟩]
def state18 : List Endpoint := [⟨18, true, (89329/250000)⟩, ⟨58, true, (415611/1000000)⟩, ⟨15, true, (162399/500000)⟩, ⟨48, true, (65153/200000)⟩, ⟨13, true, (43669/125000)⟩, ⟨148, true, (603/3125)⟩, ⟨17, true, (69399/500000)⟩, ⟨368, true, (95029/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [10, 15, 43], ⟨123, true, (35863/100000)⟩⟩, ⟨.polynomial 26, [50, 49, 9], ⟨258, true, (359721/1000000)⟩⟩, ⟨.polynomial 34, [1, 48, 54, 49, 30], ⟨138, true, (28043/250000)⟩⟩, ⟨.polynomial 35, [7, 45, 5, 50, 27], ⟨14, true, (54659/200000)⟩⟩, ⟨.polynomial 5, [51, 16, 47, 46, 28], ⟨146, true, (93077/500000)⟩⟩, ⟨.polynomial 6, [52, 58, 0, 62, 48, 8, 34], ⟨346, true, (469/4000)⟩⟩, ⟨.polynomial 28, [51, 59, 18, 63, 49, 7, 35], ⟨356, true, (155493/1000000)⟩⟩, ⟨.polynomial 29, [50, 5, 14, 57, 4, 56, 34], ⟨168, true, (101019/1000000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (101019/1000000)⟩, ⟨356, true, (155493/1000000)⟩, ⟨346, true, (469/4000)⟩, ⟨146, true, (93077/500000)⟩, ⟨14, true, (54659/200000)⟩, ⟨138, true, (28043/250000)⟩, ⟨258, true, (359721/1000000)⟩, ⟨123, true, (35863/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 8, [53, 67, 10, 18, 12, 57, 42], ⟨126, true, (27977/200000)⟩⟩, ⟨.polynomial 12, [22, 52, 58, 56, 60, 54, 35], ⟨456, true, (94567/500000)⟩⟩, ⟨.polynomial 36, [71, 22, 6, 59, 70, 0, 35], ⟨56, true, (148919/1000000)⟩⟩, ⟨.polynomial 30, [16, 66, 11, 52, 14, 49, 42], ⟨578, true, (54099/500000)⟩⟩, ⟨.polynomial 31, [52, 18, 13, 51, 15, 50, 44], ⟨178, true, (14829/125000)⟩⟩, ⟨.polynomial 15, [23, 4, 56], ⟨123, true, (89671/250000)⟩⟩, ⟨.polynomial 32, [52, 2, 1], ⟨158, true, (31983/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [50, 9, 71, 73, 17, 60, 57], ⟨156, true, (31371/100000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (31371/100000)⟩, ⟨158, true, (31983/100000)⟩, ⟨123, true, (89671/250000)⟩, ⟨178, true, (14829/125000)⟩, ⟨578, true, (54099/500000)⟩, ⟨56, true, (148919/1000000)⟩, ⟨456, true, (94567/500000)⟩, ⟨126, true, (27977/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [49, 59, 25, 74, 19, 62, 21], ⟨468, true, (34971/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 9, 70, 26, 79, 3, 69], ⟨236, true, (62907/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [45, 11, 67, 0, 78, 22, 20], ⟨16, true, (163391/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 62, 10, 1, 17, 63, 4], ⟨568, true, (2716/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 15, 11, 71, 72, 66, 17], ⟨368, true, (47517/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [43, 57, 58, 44, 23, 2, 75], ⟨17, true, (138817/1000000)⟩⟩, ⟨.polynomial 19, [25, 51], ⟨148, true, (193143/1000000)⟩⟩, ⟨.polynomial 20, [81, 4, 66], ⟨13, true, (349391/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (349391/1000000)⟩, ⟨148, true, (193143/1000000)⟩, ⟨17, true, (138817/1000000)⟩, ⟨368, true, (47517/500000)⟩, ⟨568, true, (2716/15625)⟩, ⟨16, true, (163391/1000000)⟩, ⟨236, true, (62907/500000)⟩, ⟨468, true, (34971/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨13, true, (349391/1000000)⟩, ⟨148, true, (193143/1000000)⟩, ⟨17, true, (138817/1000000)⟩, ⟨368, true, (47517/500000)⟩, ⟨568, true, (2716/15625)⟩, ⟨16, true, (163391/1000000)⟩, ⟨236, true, (62907/500000)⟩, ⟨468, true, (34971/250000)⟩, ⟨156, true, (31371/100000)⟩, ⟨56, true, (148919/1000000)⟩, ⟨456, true, (94567/500000)⟩, ⟨126, true, (27977/200000)⟩, ⟨168, true, (101019/1000000)⟩, ⟨569, true, (285333/1000000)⟩, ⟨569, false, (122677/200000)⟩, ⟨567, true, (99333/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 21, [48, 45, 7], ⟨48, true, (81471/250000)⟩⟩, ⟨.polynomial 22, [48, 3, 31], ⟨15, true, (324817/1000000)⟩⟩, ⟨.polynomial 23, [11, 47, 6], ⟨58, true, (415743/1000000)⟩⟩, ⟨.polynomial 24, [8, 48, 15], ⟨18, true, (35741/100000)⟩⟩, ⟨.polynomial 33, [10, 15, 39], ⟨123, true, (358699/1000000)⟩⟩, ⟨.polynomial 26, [46, 45, 9], ⟨258, true, (22489/62500)⟩⟩, ⟨.polynomial 34, [1, 44, 50, 45, 26], ⟨138, true, (112181/1000000)⟩⟩, ⟨.polynomial 35, [7, 41, 5, 46, 23], ⟨14, true, (273317/1000000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (273317/1000000)⟩, ⟨138, true, (112181/1000000)⟩, ⟨258, true, (22489/62500)⟩, ⟨123, true, (358699/1000000)⟩, ⟨18, true, (35741/100000)⟩, ⟨58, true, (415743/1000000)⟩, ⟨15, true, (324817/1000000)⟩, ⟨48, true, (81471/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [47, 16, 43, 42, 24], ⟨146, true, (186161/1000000)⟩⟩, ⟨.polynomial 6, [48, 54, 0, 58, 44, 8, 30], ⟨346, true, (58633/500000)⟩⟩, ⟨.polynomial 28, [47, 55, 18, 59, 45, 7, 31], ⟨356, true, (155511/1000000)⟩⟩, ⟨.polynomial 29, [46, 5, 14, 53, 4, 52, 30], ⟨168, true, (20207/200000)⟩⟩, ⟨.polynomial 8, [49, 63, 10, 18, 12, 53, 38], ⟨126, true, (139897/1000000)⟩⟩, ⟨.polynomial 36, [66, 21, 5, 54, 65, 23, 30], ⟨56, true, (74463/500000)⟩⟩, ⟨.polynomial 30, [15, 61, 10, 47, 13, 44, 37], ⟨578, true, (54123/500000)⟩⟩, ⟨.polynomial 31, [47, 17, 12, 46, 14, 45, 39], ⟨178, true, (29667/250000)⟩⟩]
def state23 : List Endpoint := [⟨178, true, (29667/250000)⟩, ⟨578, true, (54123/500000)⟩, ⟨56, true, (74463/500000)⟩, ⟨126, true, (139897/1000000)⟩, ⟨168, true, (20207/200000)⟩, ⟨356, true, (155511/1000000)⟩, ⟨346, true, (58633/500000)⟩, ⟨146, true, (186161/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [22, 3, 51], ⟨123, true, (358711/1000000)⟩⟩, ⟨.polynomial 32, [47, 2, 1], ⟨158, true, (159957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [45, 8, 66, 68, 16, 55, 52], ⟨156, true, (313713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [44, 54, 24, 69, 18, 57, 20], ⟨468, true, (139927/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [42, 50, 22, 67, 71, 61, 7], ⟨267, true, (12451/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [42, 9, 66, 26, 75, 4, 65], ⟨236, true, (125817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [41, 11, 63, 0, 74, 22, 20], ⟨16, true, (817/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [41, 58, 10, 1, 17, 59, 5], ⟨568, true, (5433/31250)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (5433/31250)⟩, ⟨16, true, (817/5000)⟩, ⟨236, true, (125817/1000000)⟩, ⟨267, true, (12451/125000)⟩, ⟨468, true, (139927/1000000)⟩, ⟨156, true, (313713/1000000)⟩, ⟨158, true, (159957/500000)⟩, ⟨123, true, (358711/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 15, 11, 67, 68, 62, 17], ⟨368, true, (19007/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [39, 53, 54, 40, 23, 2, 71], ⟨17, true, (138821/1000000)⟩⟩, ⟨.polynomial 19, [25, 47], ⟨148, true, (193213/1000000)⟩⟩, ⟨.polynomial 20, [77, 4, 62], ⟨13, true, (1747/5000)⟩⟩, ⟨.polynomial 21, [76, 73, 8], ⟨48, true, (325927/1000000)⟩⟩, ⟨.polynomial 22, [76, 3, 59], ⟨15, true, (324821/1000000)⟩⟩, ⟨.polynomial 23, [16, 75, 6], ⟨58, true, (207891/500000)⟩⟩, ⟨.polynomial 24, [8, 76, 19], ⟨18, true, (71487/200000)⟩⟩]
def state25 : List Endpoint := [⟨18, true, (71487/200000)⟩, ⟨58, true, (207891/500000)⟩, ⟨15, true, (324821/1000000)⟩, ⟨48, true, (325927/1000000)⟩, ⟨13, true, (1747/5000)⟩, ⟨148, true, (193213/1000000)⟩, ⟨17, true, (138821/1000000)⟩, ⟨368, true, (19007/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨18, true, (71487/200000)⟩, ⟨58, true, (207891/500000)⟩, ⟨15, true, (324821/1000000)⟩, ⟨48, true, (325927/1000000)⟩, ⟨13, true, (1747/5000)⟩, ⟨148, true, (193213/1000000)⟩, ⟨17, true, (138821/1000000)⟩, ⟨368, true, (19007/200000)⟩, ⟨568, true, (5433/31250)⟩, ⟨16, true, (817/5000)⟩, ⟨236, true, (125817/1000000)⟩, ⟨267, true, (12451/125000)⟩, ⟨156, true, (313713/1000000)⟩, ⟨126, true, (139897/1000000)⟩, ⟨456, true, (94567/500000)⟩, ⟨569, true, (285333/1000000)⟩, ⟨569, false, (122677/200000)⟩, ⟨567, true, (99333/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 19, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [10, 13, 36], ⟨123, true, (179357/500000)⟩⟩, ⟨.polynomial 26, [43, 42, 9], ⟨258, true, (22491/62500)⟩⟩, ⟨.polynomial 34, [1, 41, 46, 42, 24], ⟨138, true, (112183/1000000)⟩⟩, ⟨.polynomial 35, [7, 38, 5, 43, 21], ⟨14, true, (273321/1000000)⟩⟩, ⟨.polynomial 5, [44, 16, 40, 39, 22], ⟨146, true, (93081/500000)⟩⟩, ⟨.polynomial 6, [45, 50, 0, 54, 41, 8, 28], ⟨346, true, (117271/1000000)⟩⟩, ⟨.polynomial 28, [44, 51, 18, 55, 42, 7, 29], ⟨356, true, (38879/250000)⟩⟩, ⟨.polynomial 29, [43, 5, 14, 50, 4, 49, 28], ⟨168, true, (1263/12500)⟩⟩]
def state26 : List Endpoint := [⟨168, true, (1263/12500)⟩, ⟨356, true, (38879/250000)⟩, ⟨346, true, (117271/1000000)⟩, ⟨146, true, (93081/500000)⟩, ⟨14, true, (273321/1000000)⟩, ⟨138, true, (112183/1000000)⟩, ⟨258, true, (22491/62500)⟩, ⟨123, true, (179357/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 8, [46, 59, 10, 18, 12, 50, 35], ⟨126, true, (1399/10000)⟩⟩, ⟨.polynomial 36, [62, 21, 5, 51, 61, 23, 28], ⟨56, true, (148927/1000000)⟩⟩, ⟨.polynomial 30, [15, 57, 10, 44, 13, 41, 34], ⟨578, true, (108263/1000000)⟩⟩, ⟨.polynomial 31, [44, 17, 12, 43, 14, 42, 36], ⟨178, true, (2967/25000)⟩⟩, ⟨.polynomial 15, [22, 3, 48], ⟨123, true, (358717/1000000)⟩⟩, ⟨.polynomial 32, [44, 2, 1], ⟨158, true, (319943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [42, 8, 62, 64, 16, 52, 49], ⟨156, true, (156857/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [41, 51, 24, 65, 18, 54, 20], ⟨468, true, (139943/1000000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (139943/1000000)⟩, ⟨156, true, (156857/500000)⟩, ⟨158, true, (319943/1000000)⟩, ⟨123, true, (358717/1000000)⟩, ⟨178, true, (2967/25000)⟩, ⟨578, true, (108263/1000000)⟩, ⟨56, true, (148927/1000000)⟩, ⟨126, true, (1399/10000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [39, 8, 61, 25, 70, 3, 60], ⟨236, true, (62909/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [38, 10, 59, 0, 69, 21, 19], ⟨16, true, (81701/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [38, 54, 9, 1, 16, 55, 4], ⟨568, true, (86933/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [35, 48, 49, 36, 21, 1, 65], ⟨17, true, (69411/500000)⟩⟩, ⟨.polynomial 19, [23, 43], ⟨148, true, (193239/1000000)⟩⟩, ⟨.polynomial 20, [71, 3, 57], ⟨13, true, (174701/500000)⟩⟩, ⟨.polynomial 21, [70, 67, 6], ⟨48, true, (325943/1000000)⟩⟩, ⟨.polynomial 22, [70, 3, 54], ⟨15, true, (162411/500000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (162411/500000)⟩, ⟨48, true, (325943/1000000)⟩, ⟨13, true, (174701/500000)⟩, ⟨148, true, (193239/1000000)⟩, ⟨17, true, (69411/500000)⟩, ⟨568, true, (86933/500000)⟩, ⟨16, true, (81701/500000)⟩, ⟨236, true, (62909/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨15, true, (162411/500000)⟩, ⟨48, true, (325943/1000000)⟩, ⟨13, true, (174701/500000)⟩, ⟨148, true, (193239/1000000)⟩, ⟨17, true, (69411/500000)⟩, ⟨568, true, (86933/500000)⟩, ⟨16, true, (81701/500000)⟩, ⟨236, true, (62909/500000)⟩, ⟨156, true, (156857/500000)⟩, ⟨56, true, (148927/1000000)⟩, ⟨126, true, (1399/10000)⟩, ⟨168, true, (1263/12500)⟩, ⟨267, true, (12451/125000)⟩, ⟨456, true, (94567/500000)⟩, ⟨569, true, (285333/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15, 16, 35, 38, 39, 42, 43, 44, 47, 48, 49, 50, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 71, 72, 73, 74, 76, 77] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [9, 35, 5], ⟨58, true, (415793/1000000)⟩⟩, ⟨.polynomial 24, [7, 36, 12], ⟨18, true, (178721/500000)⟩⟩, ⟨.polynomial 33, [9, 12, 30], ⟨123, true, (179359/500000)⟩⟩, ⟨.polynomial 26, [37, 36, 8], ⟨258, true, (179933/500000)⟩⟩, ⟨.polynomial 35, [6, 31, 4, 36, 19], ⟨14, true, (273323/1000000)⟩⟩, ⟨.polynomial 5, [37, 13, 33, 32, 20], ⟨146, true, (186163/1000000)⟩⟩, ⟨.polynomial 6, [38, 41, 0, 44, 34, 7, 24], ⟨346, true, (117273/1000000)⟩⟩, ⟨.polynomial 36, [48, 15, 2, 41, 47, 20, 23], ⟨56, true, (2327/15625)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (2327/15625)⟩, ⟨346, true, (117273/1000000)⟩, ⟨146, true, (186163/1000000)⟩, ⟨14, true, (273323/1000000)⟩, ⟨258, true, (179933/500000)⟩, ⟨123, true, (179359/500000)⟩, ⟨18, true, (178721/500000)⟩, ⟨58, true, (415793/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [11, 44, 6, 34, 9, 31, 27], ⟨578, true, (10827/100000)⟩⟩, ⟨.polynomial 31, [34, 13, 8, 33, 10, 32, 29], ⟨178, true, (118683/1000000)⟩⟩, ⟨.polynomial 32, [33, 1, 0], ⟨158, true, (319953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [33, 4, 48, 50, 11, 41, 38], ⟨156, true, (62743/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [33, 40, 18, 51, 13, 43, 15], ⟨468, true, (139949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [30, 41, 23, 20, 9, 42, 2], ⟨568, true, (173869/1000000)⟩⟩, ⟨.polynomial 21, [51, 49, 1], ⟨48, true, (325949/1000000)⟩⟩, ⟨.polynomial 23, [7, 50, 1], ⟨58, true, (415797/1000000)⟩⟩]
def state30 : List Endpoint := [⟨58, true, (415797/1000000)⟩, ⟨48, true, (325949/1000000)⟩, ⟨568, true, (173869/1000000)⟩, ⟨468, true, (139949/1000000)⟩, ⟨156, true, (62743/200000)⟩, ⟨158, true, (319953/1000000)⟩, ⟨178, true, (118683/1000000)⟩, ⟨578, true, (10827/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨58, true, (415797/1000000)⟩, ⟨48, true, (325949/1000000)⟩, ⟨156, true, (62743/200000)⟩, ⟨123, true, (179359/500000)⟩, ⟨17, true, (69411/500000)⟩, ⟨236, true, (62909/500000)⟩, ⟨267, true, (12451/125000)⟩, ⟨569, true, (285333/1000000)⟩, ⟨18, false, (189/251)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 4, 13, 20, 23, 28, 30, 34, 40, 44, 46, 47, 50, 51, 54] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [11, 14, 2, 15, 10, 0, 8], ⟨356, true, (155519/1000000)⟩⟩, ⟨.polynomial 37, [6, 14, 0], ⟨235, true, (374337/1000000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (374337/1000000)⟩, ⟨356, true, (155519/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-325949/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-374337/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-179359/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-62909/500000),[])]
def factor5 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-285333/1000000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-69411/500000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-12451/125000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (325949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((325949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (374337/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((374337/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (179359/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((179359/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (62909/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((62909/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (285333/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((285333/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (69411/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((69411/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (12451/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((12451/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(220939/500000)), ((545223/1000000),(220/251)), ((110177/250000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((184361/1000000),(161721/250000)), ((282561/500000),(220/251)), ((715409/1000000),1), ((31/251),(275273/500000)), ((31/251),(102463/200000)), ((702049/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(46723/100000)), ((53277/100000),(220/251)), ((88119/200000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((236479/1000000),(161721/250000)), ((167091/1000000),(533911/1000000)), ((172253/1000000),(161721/250000)), ((69323/125000),(220/251)), ((704711/1000000),1), ((31/251),(275273/500000)), ((31/251),(3337/6250)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(88119/200000)⟩, ⟨0,11,false,(275273/500000)⟩, ⟨1,1,false,(251079/500000)⟩, ⟨2,1,false,(46723/100000)⟩, ⟨2,2,true,(53277/100000)⟩, ⟨3,10,true,(704711/1000000)⟩, ⟨4,7,true,(167091/1000000)⟩, ⟨5,12,false,(3337/6250)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(46723/100000)), ((53277/100000),(220/251)), ((110177/250000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((152221/500000),(603299/1000000)), ((43301/200000),(533911/1000000)), ((184361/1000000),(161721/250000)), ((565049/1000000),(220/251)), ((704711/1000000),1), ((31/251),(275273/500000)), ((31/251),(102463/200000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨6,6,false,(603299/1000000)⟩, ⟨7,8,true,(184361/1000000)⟩, ⟨8,6,true,(199/800)⟩, ⟨9,9,true,(565049/1000000)⟩, ⟨10,7,true,(43301/200000)⟩, ⟨11,6,true,(152221/500000)⟩, ⟨0,3,true,(110177/250000)⟩, ⟨5,12,false,(102463/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨6,2,true,(545223/1000000)⟩, ⟨6,6,false,(110777/200000)⟩, ⟨6,7,false,(116487/250000)⟩, ⟨9,9,true,(282561/500000)⟩, ⟨11,1,false,(220939/500000)⟩, ⟨3,10,true,(715409/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact coordinate_bounds p hbox hs hstate31


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4324801519/31250000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-87173530769/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-15924671509/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-57627559/1575025000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1506179939529/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-20856576253/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2889545749/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9899503469231/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-943187992383/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10014491/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (137624439/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (117570467/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113375561/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (245180103743/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (137624439/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((137624439/251000000))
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
    cap_seed hs (3,4,5) true (117570467/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((117570467/251000000))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6665679427/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6665679427/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133429533/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133429533/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (113375561/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-113375561/251000000))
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (245180103743/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-245180103743/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (2101204857/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2101204857/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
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
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [[(1,[14, 578]), (-1,[148, 57]), (-1,[18, 457]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [38, 36, 27], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [54, 30, 52, 32, 16], ⟨356, true, (9419/62500)⟩⟩, ⟨.polynomial 2, [44, 34, 42, 35, 11], ⟨138, true, (102963/1000000)⟩⟩, ⟨.polynomial 3, [36, 28, 35, 31, 7], ⟨148, true, (5803/40000)⟩⟩, ⟨.polynomial 4, [57, 26, 50, 35, 16], ⟨357, true, (9419/62500)⟩⟩, ⟨.polynomial 5, [44, 27, 42, 29, 7], ⟨127, true, (140609/1000000)⟩⟩, ⟨.polynomial 6, [39, 29, 35, 34, 9], ⟨146, true, (173383/1000000)⟩⟩, ⟨.polynomial 7, [40, 50, 0, 57, 36, 55, 17], ⟨346, true, (5583/50000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (5583/50000)⟩, ⟨146, true, (173383/1000000)⟩, ⟨127, true, (140609/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨148, true, (5803/40000)⟩, ⟨138, true, (102963/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨245, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 44, 37, 64, 59, 45, 16], ⟨16, true, (97733/1000000)⟩⟩, ⟨.polynomial 9, [40, 63, 56, 50, 61, 45, 25], ⟨126, true, (11561/100000)⟩⟩, ⟨.polynomial 10, [66, 39, 46, 62, 64, 41, 17], ⟨56, true, (138693/1000000)⟩⟩, ⟨.polynomial 11, [60, 8, 54, 44, 59, 40, 26], ⟨468, true, (117471/1000000)⟩⟩, ⟨.polynomial 12, [1, 9, 55, 43, 57, 41, 27], ⟨568, true, (67929/500000)⟩⟩, ⟨.polynomial 13, [12, 42, 49, 46, 51, 44, 20], ⟨456, true, (89837/500000)⟩⟩, ⟨.polynomial 14, [71, 36, 53, 60, 69, 40, 27], ⟨257, true, (26627/250000)⟩⟩, ⟨.polynomial 15, [66, 6, 44], ⟨13, true, (283733/1000000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (283733/1000000)⟩, ⟨257, true, (26627/250000)⟩, ⟨456, true, (89837/500000)⟩, ⟨568, true, (67929/500000)⟩, ⟨468, true, (117471/1000000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨126, true, (11561/100000)⟩, ⟨16, true, (97733/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 59, 4], ⟨48, true, (303471/1000000)⟩⟩, ⟨.polynomial 17, [6, 60, 4], ⟨58, true, (367551/1000000)⟩⟩, ⟨.polynomial 18, [59, 54, 16], ⟨235, true, (5261/15625)⟩⟩, ⟨.polynomial 19, [57, 55, 5], ⟨245, true, (182837/500000)⟩⟩, ⟨.polynomial 20, [5, 14, 42], ⟨125, true, (340117/1000000)⟩⟩, ⟨.polynomial 21, [57, 56, 8], ⟨258, true, (160929/500000)⟩⟩, ⟨.polynomial 22, [69, 23], ⟨16, true, (6411/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [40, 15, 72, 74, 70, 54, 51], ⟨156, true, (76857/250000)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (76857/250000)⟩, ⟨16, true, (6411/62500)⟩, ⟨258, true, (160929/500000)⟩, ⟨125, true, (340117/1000000)⟩, ⟨245, true, (182837/500000)⟩, ⟨235, true, (5261/15625)⟩, ⟨58, true, (367551/1000000)⟩, ⟨48, true, (303471/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [41, 16, 73, 75, 70, 19, 50], ⟨567, true, (49747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [40, 54, 2, 76, 8, 57, 21], ⟨468, true, (25999/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [41, 55, 3, 77, 8, 56, 47], ⟨568, true, (19737/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [38, 0, 70, 16, 85, 8, 67], ⟨236, true, (59429/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [36, 26, 64, 0, 83, 12, 75], ⟨16, true, (36479/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [36, 58, 19, 1, 9, 63, 57], ⟨456, true, (185633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [37, 59, 20, 2, 8, 60, 51], ⟨568, true, (31749/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [37, 1, 67, 69, 39, 65], ⟨356, false, (533363/1000000)⟩⟩]
def state3 : List Endpoint := [⟨356, false, (533363/1000000)⟩, ⟨568, true, (31749/200000)⟩, ⟨456, true, (185633/1000000)⟩, ⟨16, true, (36479/250000)⟩, ⟨236, true, (59429/500000)⟩, ⟨568, true, (19737/125000)⟩, ⟨468, true, (25999/200000)⟩, ⟨567, true, (49747/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨356, false, (533363/1000000)⟩, ⟨568, true, (31749/200000)⟩, ⟨456, true, (185633/1000000)⟩, ⟨16, true, (36479/250000)⟩, ⟨236, true, (59429/500000)⟩, ⟨468, true, (25999/200000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (76857/250000)⟩, ⟨125, true, (340117/1000000)⟩, ⟨48, true, (303471/1000000)⟩, ⟨257, true, (26627/250000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨126, true, (11561/100000)⟩, ⟨146, true, (173383/1000000)⟩, ⟨138, true, (102963/1000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨145, false, (137624439/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113375561/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (245180103743/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 11, 15, 17, 21, 22, 25, 29, 32, 34, 35, 37, 39, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 75, 76, 78, 79, 81, 82, 83, 86, 87, 89, 90] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [18, 13, 12, 43, 45, 39, 14], ⟨368, true, (94057/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [17, 32, 33, 35, 45, 9], ⟨127, true, (7043/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [17, 30, 32, 8, 51, 5, 49], ⟨17, true, (65331/500000)⟩⟩, ⟨.polynomial 23, [12, 25], ⟨148, true, (7197/40000)⟩⟩, ⟨.polynomial 24, [56, 7, 40], ⟨13, true, (82979/250000)⟩⟩, ⟨.polynomial 25, [55, 51, 10], ⟨48, true, (63199/200000)⟩⟩, ⟨.polynomial 26, [54, 3, 37], ⟨15, true, (158331/500000)⟩⟩, ⟨.polynomial 27, [18, 53, 8], ⟨58, true, (195219/500000)⟩⟩]
def state4 : List Endpoint := [⟨58, true, (195219/500000)⟩, ⟨15, true, (158331/500000)⟩, ⟨48, true, (63199/200000)⟩, ⟨13, true, (82979/250000)⟩, ⟨148, true, (7197/40000)⟩, ⟨17, true, (65331/500000)⟩, ⟨127, true, (7043/50000)⟩, ⟨368, true, (94057/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 28, [11, 54, 37], ⟨18, true, (82979/250000)⟩⟩, ⟨.polynomial 0, [52, 51, 11], ⟨245, true, (371633/1000000)⟩⟩, ⟨.polynomial 29, [20, 8, 41], ⟨125, true, (21273/62500)⟩⟩, ⟨.polynomial 30, [53, 52, 12], ⟨258, true, (68949/200000)⟩⟩, ⟨.polynomial 31, [18, 42, 40], ⟨569, true, (142747/500000)⟩⟩, ⟨.polynomial 32, [51, 12, 50, 49, 13], ⟨138, true, (2749/25000)⟩⟩, ⟨.polynomial 33, [9, 49, 7, 54, 31], ⟨14, true, (268843/1000000)⟩⟩, ⟨.polynomial 5, [59, 46, 4, 47, 31], ⟨127, true, (70451/500000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (70451/500000)⟩, ⟨14, true, (268843/1000000)⟩, ⟨138, true, (2749/25000)⟩, ⟨569, true, (142747/500000)⟩, ⟨258, true, (68949/200000)⟩, ⟨125, true, (21273/62500)⟩, ⟨245, true, (371633/1000000)⟩, ⟨18, true, (82979/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [56, 23, 52, 51, 33], ⟨146, true, (94017/500000)⟩⟩, ⟨.polynomial 7, [57, 63, 0, 68, 53, 11, 39], ⟨346, true, (118039/1000000)⟩⟩, ⟨.polynomial 34, [56, 64, 25, 69, 54, 10, 40], ⟨356, true, (151847/1000000)⟩⟩, ⟨.polynomial 35, [55, 7, 18, 8, 5, 61, 39], ⟨168, true, (3947/40000)⟩⟩, ⟨.polynomial 9, [58, 73, 13, 24, 15, 62, 46], ⟨126, true, (134563/1000000)⟩⟩, ⟨.polynomial 13, [11, 57, 63, 61, 64, 59, 40], ⟨456, true, (190923/1000000)⟩⟩, ⟨.polynomial 36, [77, 29, 7, 64, 76, 0, 40], ⟨56, true, (146641/1000000)⟩⟩, ⟨.polynomial 37, [19, 71, 14, 57, 17, 54, 46], ⟨578, true, (25561/250000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (25561/250000)⟩, ⟨56, true, (146641/1000000)⟩, ⟨456, true, (190923/1000000)⟩, ⟨126, true, (134563/1000000)⟩, ⟨168, true, (3947/40000)⟩, ⟨356, true, (151847/1000000)⟩, ⟨346, true, (118039/1000000)⟩, ⟨146, true, (94017/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [57, 21, 16, 56, 18, 55, 48], ⟨178, true, (4513/40000)⟩⟩, ⟨.polynomial 39, [29, 4, 61], ⟨123, true, (346421/1000000)⟩⟩, ⟨.polynomial 19, [69, 68, 4], ⟨245, true, (376923/1000000)⟩⟩, ⟨.polynomial 20, [37, 11, 58], ⟨125, true, (34041/100000)⟩⟩, ⟨.polynomial 40, [59, 4, 3], ⟨158, true, (308069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 11, 79, 81, 22, 67, 64], ⟨156, true, (39101/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [55, 66, 33, 82, 24, 69, 26], ⟨468, true, (136671/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [53, 11, 77, 34, 87, 5, 76], ⟨236, true, (124299/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (124299/1000000)⟩, ⟨468, true, (136671/1000000)⟩, ⟨156, true, (39101/125000)⟩, ⟨158, true, (308069/1000000)⟩, ⟨125, true, (34041/100000)⟩, ⟨245, true, (376923/1000000)⟩, ⟨123, true, (346421/1000000)⟩, ⟨178, true, (4513/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 13, 74, 0, 86, 27, 25], ⟨16, true, (39857/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 69, 12, 1, 21, 70, 4], ⟨568, true, (84489/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 17, 13, 77, 79, 73, 20], ⟨368, true, (94799/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [51, 66, 67, 69, 79, 7], ⟨127, true, (14091/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [51, 64, 66, 42, 29, 3, 83], ⟨17, true, (17341/125000)⟩⟩, ⟨.polynomial 23, [31, 59], ⟨148, true, (3747/20000)⟩⟩, ⟨.polynomial 24, [90, 5, 74], ⟨13, true, (86357/250000)⟩⟩, ⟨.polynomial 25, [89, 85, 8], ⟨48, true, (322671/1000000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (322671/1000000)⟩, ⟨13, true, (86357/250000)⟩, ⟨148, true, (3747/20000)⟩, ⟨17, true, (17341/125000)⟩, ⟨127, true, (14091/100000)⟩, ⟨368, true, (94799/1000000)⟩, ⟨568, true, (84489/500000)⟩, ⟨16, true, (39857/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨48, true, (322671/1000000)⟩, ⟨13, true, (86357/250000)⟩, ⟨148, true, (3747/20000)⟩, ⟨17, true, (17341/125000)⟩, ⟨127, true, (14091/100000)⟩, ⟨368, true, (94799/1000000)⟩, ⟨568, true, (84489/500000)⟩, ⟨16, true, (39857/250000)⟩, ⟨236, true, (124299/1000000)⟩, ⟨156, true, (39101/125000)⟩, ⟨245, true, (376923/1000000)⟩, ⟨56, true, (146641/1000000)⟩, ⟨126, true, (134563/1000000)⟩, ⟨168, true, (3947/40000)⟩, ⟨569, true, (142747/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨257, true, (26627/250000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨145, false, (137624439/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113375561/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (245180103743/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 17, 19, 20, 27, 46, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [49, 3, 32], ⟨15, true, (40591/125000)⟩⟩, ⟨.polynomial 27, [12, 48, 7], ⟨58, true, (408619/1000000)⟩⟩, ⟨.polynomial 28, [9, 49, 15], ⟨18, true, (351103/1000000)⟩⟩, ⟨.polynomial 41, [11, 15, 40], ⟨123, true, (175931/500000)⟩⟩, ⟨.polynomial 29, [20, 8, 36], ⟨125, true, (170209/500000)⟩⟩, ⟨.polynomial 30, [48, 47, 11], ⟨258, true, (177489/500000)⟩⟩, ⟨.polynomial 2, [2, 46, 52, 47, 29], ⟨138, true, (11323/100000)⟩⟩, ⟨.polynomial 33, [8, 43, 6, 48, 26], ⟨14, true, (2773/10000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (2773/10000)⟩, ⟨138, true, (11323/100000)⟩, ⟨258, true, (177489/500000)⟩, ⟨125, true, (170209/500000)⟩, ⟨123, true, (175931/500000)⟩, ⟨18, true, (351103/1000000)⟩, ⟨58, true, (408619/1000000)⟩, ⟨15, true, (40591/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [53, 40, 3, 41, 26], ⟨127, true, (140911/1000000)⟩⟩, ⟨.polynomial 6, [50, 18, 46, 45, 28], ⟨146, true, (95403/500000)⟩⟩, ⟨.polynomial 7, [51, 57, 0, 61, 47, 10, 34], ⟨346, true, (59603/500000)⟩⟩, ⟨.polynomial 34, [50, 58, 20, 62, 48, 9, 35], ⟨356, true, (154757/1000000)⟩⟩, ⟨.polynomial 35, [49, 6, 17, 7, 5, 55, 34], ⟨168, true, (20137/200000)⟩⟩, ⟨.polynomial 9, [52, 66, 12, 21, 14, 56, 41], ⟨126, true, (69553/500000)⟩⟩, ⟨.polynomial 13, [24, 51, 57, 55, 58, 53, 35], ⟨456, true, (191669/1000000)⟩⟩, ⟨.polynomial 36, [70, 24, 7, 58, 69, 0, 35], ⟨56, true, (14933/100000)⟩⟩]
def state10 : List Endpoint := [⟨56, true, (14933/100000)⟩, ⟨456, true, (191669/1000000)⟩, ⟨126, true, (69553/500000)⟩, ⟨168, true, (20137/200000)⟩, ⟨356, true, (154757/1000000)⟩, ⟨346, true, (59603/500000)⟩, ⟨146, true, (95403/500000)⟩, ⟨127, true, (140911/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 37, [18, 65, 13, 51, 16, 48, 41], ⟨578, true, (21271/200000)⟩⟩, ⟨.polynomial 38, [51, 20, 15, 50, 17, 49, 43], ⟨178, true, (117263/1000000)⟩⟩, ⟨.polynomial 39, [26, 4, 55], ⟨123, true, (71281/200000)⟩⟩, ⟨.polynomial 19, [63, 62, 4], ⟨245, true, (377669/1000000)⟩⟩, ⟨.polynomial 20, [36, 11, 52], ⟨125, true, (340419/1000000)⟩⟩, ⟨.polynomial 40, [53, 4, 3], ⟨158, true, (158309/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [51, 11, 72, 74, 21, 61, 58], ⟨156, true, (39253/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [50, 60, 30, 75, 23, 63, 25], ⟨468, true, (69329/500000)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (69329/500000)⟩, ⟨156, true, (39253/125000)⟩, ⟨158, true, (158309/500000)⟩, ⟨125, true, (340419/1000000)⟩, ⟨245, true, (377669/1000000)⟩, ⟨123, true, (71281/200000)⟩, ⟨178, true, (117263/1000000)⟩, ⟨578, true, (21271/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [48, 11, 71, 31, 80, 5, 70], ⟨236, true, (31383/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [47, 13, 68, 0, 79, 26, 24], ⟨16, true, (20351/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [47, 63, 12, 1, 20, 64, 4], ⟨568, true, (5389/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 17, 13, 71, 73, 67, 20], ⟨368, true, (47573/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [45, 58, 59, 43, 27, 2, 76], ⟨17, true, (140533/1000000)⟩⟩, ⟨.polynomial 23, [29, 53], ⟨148, true, (47827/250000)⟩⟩, ⟨.polynomial 24, [82, 4, 67], ⟨13, true, (43601/125000)⟩⟩, ⟨.polynomial 25, [81, 78, 7], ⟨48, true, (162329/500000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (162329/500000)⟩, ⟨13, true, (43601/125000)⟩, ⟨148, true, (47827/250000)⟩, ⟨17, true, (140533/1000000)⟩, ⟨368, true, (47573/500000)⟩, ⟨568, true, (5389/31250)⟩, ⟨16, true, (20351/125000)⟩, ⟨236, true, (31383/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨48, true, (162329/500000)⟩, ⟨13, true, (43601/125000)⟩, ⟨148, true, (47827/250000)⟩, ⟨17, true, (140533/1000000)⟩, ⟨368, true, (47573/500000)⟩, ⟨568, true, (5389/31250)⟩, ⟨16, true, (20351/125000)⟩, ⟨236, true, (31383/250000)⟩, ⟨156, true, (39253/125000)⟩, ⟨125, true, (340419/1000000)⟩, ⟨245, true, (377669/1000000)⟩, ⟨56, true, (14933/100000)⟩, ⟨126, true, (69553/500000)⟩, ⟨168, true, (20137/200000)⟩, ⟨569, true, (142747/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113375561/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 16, 18, 19, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [46, 3, 30], ⟨15, true, (326533/1000000)⟩⟩, ⟨.polynomial 27, [12, 45, 6], ⟨58, true, (207389/500000)⟩⟩, ⟨.polynomial 28, [8, 46, 15], ⟨18, true, (356493/1000000)⟩⟩, ⟨.polynomial 41, [10, 15, 38], ⟨123, true, (178819/500000)⟩⟩, ⟨.polynomial 30, [45, 44, 9], ⟨258, true, (22403/62500)⟩⟩, ⟨.polynomial 2, [1, 43, 48, 44, 26], ⟨138, true, (28511/250000)⟩⟩, ⟨.polynomial 33, [7, 40, 5, 45, 23], ⟨14, true, (139653/500000)⟩⟩, ⟨.polynomial 6, [46, 15, 42, 41, 24], ⟨146, true, (191433/1000000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (191433/1000000)⟩, ⟨14, true, (139653/500000)⟩, ⟨138, true, (28511/250000)⟩, ⟨258, true, (22403/62500)⟩, ⟨123, true, (178819/500000)⟩, ⟨18, true, (356493/1000000)⟩, ⟨58, true, (207389/500000)⟩, ⟨15, true, (326533/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [47, 52, 0, 56, 43, 8, 30], ⟨346, true, (119529/1000000)⟩⟩, ⟨.polynomial 34, [46, 53, 17, 57, 44, 7, 31], ⟨356, true, (38917/250000)⟩⟩, ⟨.polynomial 35, [45, 5, 14, 19, 4, 51, 30], ⟨168, true, (101371/1000000)⟩⟩, ⟨.polynomial 9, [48, 61, 10, 18, 12, 52, 37], ⟨126, true, (7009/50000)⟩⟩, ⟨.polynomial 13, [22, 47, 53, 51, 54, 49, 31], ⟨456, true, (95887/500000)⟩⟩, ⟨.polynomial 36, [65, 21, 6, 54, 64, 0, 31], ⟨56, true, (149941/1000000)⟩⟩, ⟨.polynomial 37, [16, 60, 11, 47, 14, 44, 37], ⟨578, true, (21551/200000)⟩⟩, ⟨.polynomial 38, [47, 18, 13, 46, 15, 45, 39], ⟨178, true, (29651/250000)⟩⟩]
def state14 : List Endpoint := [⟨178, true, (29651/250000)⟩, ⟨578, true, (21551/200000)⟩, ⟨56, true, (149941/1000000)⟩, ⟨456, true, (95887/500000)⟩, ⟨126, true, (7009/50000)⟩, ⟨168, true, (101371/1000000)⟩, ⟨356, true, (38917/250000)⟩, ⟨346, true, (119529/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [23, 4, 51], ⟨123, true, (44839/125000)⟩⟩, ⟨.polynomial 19, [59, 58, 4], ⟨245, true, (188887/500000)⟩⟩, ⟨.polynomial 40, [48, 3, 2], ⟨158, true, (319359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [46, 10, 66, 68, 18, 56, 53], ⟨156, true, (314303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [45, 55, 26, 69, 20, 58, 22], ⟨468, true, (27899/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [43, 10, 65, 27, 74, 4, 64], ⟨236, true, (125817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [42, 12, 63, 0, 73, 23, 21], ⟨16, true, (32723/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [42, 58, 11, 1, 18, 59, 4], ⟨568, true, (43389/250000)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (43389/250000)⟩, ⟨16, true, (32723/200000)⟩, ⟨236, true, (125817/1000000)⟩, ⟨468, true, (27899/200000)⟩, ⟨156, true, (314303/1000000)⟩, ⟨158, true, (319359/1000000)⟩, ⟨245, true, (188887/500000)⟩, ⟨123, true, (44839/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [42, 16, 12, 66, 67, 62, 18], ⟨368, true, (1488/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [41, 53, 54, 40, 24, 2, 70], ⟨17, true, (28189/200000)⟩⟩, ⟨.polynomial 23, [26, 48], ⟨148, true, (96243/500000)⟩⟩, ⟨.polynomial 24, [76, 4, 62], ⟨13, true, (69923/200000)⟩⟩, ⟨.polynomial 25, [75, 72, 7], ⟨48, true, (65099/200000)⟩⟩, ⟨.polynomial 26, [75, 3, 59], ⟨15, true, (65389/200000)⟩⟩, ⟨.polynomial 27, [16, 74, 6], ⟨58, true, (416497/1000000)⟩⟩, ⟨.polynomial 28, [8, 75, 20], ⟨18, true, (178993/500000)⟩⟩]
def state16 : List Endpoint := [⟨18, true, (178993/500000)⟩, ⟨58, true, (416497/1000000)⟩, ⟨15, true, (65389/200000)⟩, ⟨48, true, (65099/200000)⟩, ⟨13, true, (69923/200000)⟩, ⟨148, true, (96243/500000)⟩, ⟨17, true, (28189/200000)⟩, ⟨368, true, (1488/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [10, 20, 67], ⟨123, true, (358997/1000000)⟩⟩, ⟨.polynomial 30, [74, 73, 9], ⟨258, true, (89889/250000)⟩⟩, ⟨.polynomial 2, [1, 72, 77, 73, 55], ⟨138, true, (22847/200000)⟩⟩, ⟨.polynomial 33, [7, 69, 5, 74, 52], ⟨14, true, (8743/31250)⟩⟩, ⟨.polynomial 6, [75, 16, 71, 70, 53], ⟨146, true, (191577/1000000)⟩⟩, ⟨.polynomial 7, [76, 81, 0, 85, 72, 8, 59], ⟨346, true, (2393/20000)⟩⟩, ⟨.polynomial 34, [75, 82, 18, 86, 73, 7, 60], ⟨356, true, (31183/200000)⟩⟩, ⟨.polynomial 35, [74, 5, 14, 48, 4, 80, 59], ⟨168, true, (10157/100000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (10157/100000)⟩, ⟨356, true, (31183/200000)⟩, ⟨346, true, (2393/20000)⟩, ⟨146, true, (191577/1000000)⟩, ⟨14, true, (8743/31250)⟩, ⟨138, true, (22847/200000)⟩, ⟨258, true, (89889/250000)⟩, ⟨123, true, (358997/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨168, true, (10157/100000)⟩, ⟨356, true, (31183/200000)⟩, ⟨346, true, (2393/20000)⟩, ⟨146, true, (191577/1000000)⟩, ⟨14, true, (8743/31250)⟩, ⟨138, true, (22847/200000)⟩, ⟨258, true, (89889/250000)⟩, ⟨18, true, (178993/500000)⟩, ⟨58, true, (416497/1000000)⟩, ⟨15, true, (65389/200000)⟩, ⟨48, true, (65099/200000)⟩, ⟨13, true, (69923/200000)⟩, ⟨148, true, (96243/500000)⟩, ⟨17, true, (28189/200000)⟩, ⟨16, true, (32723/200000)⟩, ⟨236, true, (125817/1000000)⟩, ⟨156, true, (314303/1000000)⟩, ⟨245, true, (188887/500000)⟩, ⟨125, true, (340419/1000000)⟩, ⟨569, true, (142747/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113375561/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 22, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 9, [42, 55, 9, 15, 11, 46, 31], ⟨126, true, (140431/1000000)⟩⟩, ⟨.polynomial 13, [18, 41, 47, 45, 48, 43, 25], ⟨456, true, (47947/250000)⟩⟩, ⟨.polynomial 36, [59, 18, 6, 48, 58, 0, 25], ⟨56, true, (75041/500000)⟩⟩, ⟨.polynomial 37, [15, 54, 10, 41, 13, 38, 31], ⟨578, true, (27047/250000)⟩⟩, ⟨.polynomial 38, [41, 17, 12, 40, 14, 39, 33], ⟨178, true, (29751/250000)⟩⟩, ⟨.polynomial 39, [20, 4, 45], ⟨123, true, (22453/62500)⟩⟩, ⟨.polynomial 19, [53, 52, 4], ⟨245, true, (94447/250000)⟩⟩, ⟨.polynomial 40, [42, 3, 2], ⟨158, true, (5003/15625)⟩⟩]
def state18 : List Endpoint := [⟨158, true, (5003/15625)⟩, ⟨245, true, (94447/250000)⟩, ⟨123, true, (22453/62500)⟩, ⟨178, true, (29751/250000)⟩, ⟨578, true, (27047/250000)⟩, ⟨56, true, (75041/500000)⟩, ⟨456, true, (47947/250000)⟩, ⟨126, true, (140431/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [40, 10, 60, 62, 17, 50, 47], ⟨156, true, (31437/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [39, 49, 23, 63, 19, 52, 21], ⟨468, true, (139779/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 10, 59, 24, 68, 4, 58], ⟨236, true, (125883/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [36, 12, 57, 0, 67, 22, 20], ⟨16, true, (40951/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [36, 52, 11, 1, 18, 53, 4], ⟨568, true, (86947/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [36, 16, 12, 60, 61, 56, 18], ⟨368, true, (95253/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [35, 47, 48, 34, 23, 2, 64], ⟨17, true, (141039/1000000)⟩⟩, ⟨.polynomial 23, [25, 42], ⟨148, true, (192983/1000000)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (192983/1000000)⟩, ⟨17, true, (141039/1000000)⟩, ⟨368, true, (95253/1000000)⟩, ⟨568, true, (86947/500000)⟩, ⟨16, true, (40951/250000)⟩, ⟨236, true, (125883/1000000)⟩, ⟨468, true, (139779/1000000)⟩, ⟨156, true, (31437/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [70, 4, 56], ⟨13, true, (87451/250000)⟩⟩, ⟨.polynomial 25, [69, 66, 7], ⟨48, true, (325779/1000000)⟩⟩, ⟨.polynomial 26, [69, 3, 53], ⟨15, true, (327039/1000000)⟩⟩, ⟨.polynomial 27, [16, 68, 6], ⟨58, true, (26061/62500)⟩⟩, ⟨.polynomial 28, [8, 69, 20], ⟨18, true, (179187/500000)⟩⟩, ⟨.polynomial 41, [10, 20, 61], ⟨123, true, (179657/500000)⟩⟩, ⟨.polynomial 30, [68, 67, 9], ⟨258, true, (179947/500000)⟩⟩, ⟨.polynomial 2, [1, 66, 71, 67, 49], ⟨138, true, (2857/25000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (2857/25000)⟩, ⟨258, true, (179947/500000)⟩, ⟨123, true, (179657/500000)⟩, ⟨18, true, (179187/500000)⟩, ⟨58, true, (26061/62500)⟩, ⟨15, true, (327039/1000000)⟩, ⟨48, true, (325779/1000000)⟩, ⟨13, true, (87451/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [7, 63, 5, 68, 46], ⟨14, true, (69971/250000)⟩⟩, ⟨.polynomial 6, [69, 16, 65, 64, 47], ⟨146, true, (191611/1000000)⟩⟩, ⟨.polynomial 7, [70, 75, 0, 79, 66, 8, 53], ⟨346, true, (119689/1000000)⟩⟩, ⟨.polynomial 34, [69, 76, 18, 80, 67, 7, 54], ⟨356, true, (77991/500000)⟩⟩, ⟨.polynomial 35, [68, 5, 14, 46, 4, 74, 53], ⟨168, true, (101627/1000000)⟩⟩, ⟨.polynomial 9, [71, 84, 10, 18, 12, 75, 60], ⟨126, true, (140489/1000000)⟩⟩, ⟨.polynomial 13, [23, 70, 76, 74, 77, 72, 54], ⟨456, true, (19179/100000)⟩⟩, ⟨.polynomial 36, [88, 22, 6, 77, 87, 0, 54], ⟨56, true, (30023/200000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (30023/200000)⟩, ⟨456, true, (19179/100000)⟩, ⟨126, true, (140489/1000000)⟩, ⟨168, true, (101627/1000000)⟩, ⟨356, true, (77991/500000)⟩, ⟨346, true, (119689/1000000)⟩, ⟨146, true, (191611/1000000)⟩, ⟨14, true, (69971/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨56, true, (30023/200000)⟩, ⟨456, true, (19179/100000)⟩, ⟨126, true, (140489/1000000)⟩, ⟨168, true, (101627/1000000)⟩, ⟨356, true, (77991/500000)⟩, ⟨346, true, (119689/1000000)⟩, ⟨146, true, (191611/1000000)⟩, ⟨138, true, (2857/25000)⟩, ⟨258, true, (179947/500000)⟩, ⟨18, true, (179187/500000)⟩, ⟨58, true, (26061/62500)⟩, ⟨15, true, (327039/1000000)⟩, ⟨48, true, (325779/1000000)⟩, ⟨13, true, (87451/250000)⟩, ⟨148, true, (192983/1000000)⟩, ⟨17, true, (141039/1000000)⟩, ⟨16, true, (40951/250000)⟩, ⟨236, true, (125883/1000000)⟩, ⟨125, true, (340419/1000000)⟩, ⟨569, true, (142747/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113375561/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [14, 51, 9, 38, 12, 35, 28], ⟨578, true, (108333/1000000)⟩⟩, ⟨.polynomial 38, [38, 16, 11, 37, 13, 36, 30], ⟨178, true, (1489/12500)⟩⟩, ⟨.polynomial 39, [19, 4, 42], ⟨123, true, (89843/250000)⟩⟩, ⟨.polynomial 19, [50, 49, 4], ⟨245, true, (37779/100000)⟩⟩, ⟨.polynomial 40, [39, 3, 2], ⟨158, true, (320453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [37, 10, 57, 59, 16, 47, 44], ⟨156, true, (157193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [36, 46, 22, 60, 18, 49, 20], ⟨468, true, (139889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 10, 56, 23, 65, 4, 55], ⟨236, true, (125899/1000000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (125899/1000000)⟩, ⟨468, true, (139889/1000000)⟩, ⟨156, true, (157193/500000)⟩, ⟨158, true, (320453/1000000)⟩, ⟨245, true, (37779/100000)⟩, ⟨123, true, (89843/250000)⟩, ⟨178, true, (1489/12500)⟩, ⟨578, true, (108333/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [33, 12, 54, 0, 64, 21, 19], ⟨16, true, (20481/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [33, 49, 11, 1, 17, 50, 4], ⟨568, true, (173997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [33, 16, 12, 57, 58, 53, 17], ⟨368, true, (95257/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [32, 44, 45, 31, 22, 2, 61], ⟨17, true, (141061/1000000)⟩⟩, ⟨.polynomial 23, [24, 39], ⟨148, true, (193151/1000000)⟩⟩, ⟨.polynomial 24, [67, 4, 53], ⟨13, true, (43731/125000)⟩⟩, ⟨.polynomial 25, [66, 63, 7], ⟨48, true, (325889/1000000)⟩⟩, ⟨.polynomial 26, [66, 3, 50], ⟨15, true, (327061/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (327061/1000000)⟩, ⟨48, true, (325889/1000000)⟩, ⟨13, true, (43731/125000)⟩, ⟨148, true, (193151/1000000)⟩, ⟨17, true, (141061/1000000)⟩, ⟨368, true, (95257/1000000)⟩, ⟨568, true, (173997/1000000)⟩, ⟨16, true, (20481/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [16, 65, 6], ⟨58, true, (52139/125000)⟩⟩, ⟨.polynomial 28, [8, 66, 20], ⟨18, true, (14339/40000)⟩⟩, ⟨.polynomial 41, [10, 20, 58], ⟨123, true, (89847/250000)⟩⟩, ⟨.polynomial 30, [65, 64, 9], ⟨258, true, (359997/1000000)⟩⟩, ⟨.polynomial 2, [1, 63, 68, 64, 46], ⟨138, true, (11429/100000)⟩⟩, ⟨.polynomial 33, [7, 60, 5, 65, 43], ⟨14, true, (27991/100000)⟩⟩, ⟨.polynomial 6, [66, 16, 62, 61, 44], ⟨146, true, (191619/1000000)⟩⟩, ⟨.polynomial 7, [67, 72, 0, 76, 63, 8, 50], ⟨346, true, (14963/125000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (14963/125000)⟩, ⟨146, true, (191619/1000000)⟩, ⟨14, true, (27991/100000)⟩, ⟨138, true, (11429/100000)⟩, ⟨258, true, (359997/1000000)⟩, ⟨123, true, (89847/250000)⟩, ⟨18, true, (14339/40000)⟩, ⟨58, true, (52139/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 34, [66, 73, 18, 77, 64, 7, 51], ⟨356, true, (156001/1000000)⟩⟩, ⟨.polynomial 35, [65, 5, 14, 43, 4, 71, 50], ⟨168, true, (101643/1000000)⟩⟩, ⟨.polynomial 9, [68, 81, 10, 18, 12, 72, 57], ⟨126, true, (140503/1000000)⟩⟩, ⟨.polynomial 13, [23, 67, 73, 71, 74, 69, 51], ⟨456, true, (191791/1000000)⟩⟩, ⟨.polynomial 36, [85, 22, 6, 74, 84, 0, 51], ⟨56, true, (75061/500000)⟩⟩, ⟨.polynomial 37, [16, 80, 11, 67, 14, 64, 57], ⟨578, true, (5419/50000)⟩⟩, ⟨.polynomial 38, [67, 18, 13, 66, 15, 65, 59], ⟨178, true, (29789/250000)⟩⟩, ⟨.polynomial 39, [23, 4, 71], ⟨123, true, (179701/500000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (179701/500000)⟩, ⟨178, true, (29789/250000)⟩, ⟨578, true, (5419/50000)⟩, ⟨56, true, (75061/500000)⟩, ⟨456, true, (191791/1000000)⟩, ⟨126, true, (140503/1000000)⟩, ⟨168, true, (101643/1000000)⟩, ⟨356, true, (156001/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨123, true, (179701/500000)⟩, ⟨178, true, (29789/250000)⟩, ⟨578, true, (5419/50000)⟩, ⟨56, true, (75061/500000)⟩, ⟨126, true, (140503/1000000)⟩, ⟨168, true, (101643/1000000)⟩, ⟨356, true, (156001/1000000)⟩, ⟨346, true, (14963/125000)⟩, ⟨146, true, (191619/1000000)⟩, ⟨138, true, (11429/100000)⟩, ⟨258, true, (359997/1000000)⟩, ⟨15, true, (327061/1000000)⟩, ⟨48, true, (325889/1000000)⟩, ⟨13, true, (43731/125000)⟩, ⟨148, true, (193151/1000000)⟩, ⟨16, true, (20481/125000)⟩, ⟨125, true, (340419/1000000)⟩, ⟨569, true, (142747/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113375561/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 16, 17, 18, 19, 23, 50, 51, 52, 53, 55, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 40, [30, 2, 1], ⟨158, true, (40067/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [28, 8, 46, 48, 12, 36, 33], ⟨156, true, (31439/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [27, 35, 17, 49, 14, 38, 16], ⟨468, true, (139929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [27, 8, 45, 18, 53, 3, 44], ⟨236, true, (62951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [26, 10, 43, 0, 53, 17, 15], ⟨16, true, (81929/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [26, 38, 9, 1, 15, 39, 4], ⟨568, true, (43507/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [26, 14, 10, 46, 47, 42, 15], ⟨368, true, (47629/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [26, 35, 36, 25, 18, 2, 50], ⟨17, true, (70533/500000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (70533/500000)⟩, ⟨368, true, (47629/500000)⟩, ⟨568, true, (43507/250000)⟩, ⟨16, true, (81929/500000)⟩, ⟨236, true, (62951/500000)⟩, ⟨468, true, (139929/1000000)⟩, ⟨156, true, (31439/100000)⟩, ⟨158, true, (40067/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 23, [20, 32], ⟨148, true, (3019/15625)⟩⟩, ⟨.polynomial 24, [56, 4, 42], ⟨13, true, (174929/500000)⟩⟩, ⟨.polynomial 25, [55, 52, 7], ⟨48, true, (325929/1000000)⟩⟩, ⟨.polynomial 26, [55, 3, 41], ⟨15, true, (163533/500000)⟩⟩, ⟨.polynomial 27, [15, 54, 6], ⟨58, true, (8343/20000)⟩⟩, ⟨.polynomial 41, [9, 17, 46], ⟨123, true, (71881/200000)⟩⟩, ⟨.polynomial 30, [53, 52, 8], ⟨258, true, (90007/250000)⟩⟩, ⟨.polynomial 2, [1, 51, 56, 52, 38], ⟨138, true, (114293/1000000)⟩⟩]
def state27 : List Endpoint := [⟨138, true, (114293/1000000)⟩, ⟨258, true, (90007/250000)⟩, ⟨123, true, (71881/200000)⟩, ⟨58, true, (8343/20000)⟩, ⟨15, true, (163533/500000)⟩, ⟨48, true, (325929/1000000)⟩, ⟨13, true, (174929/500000)⟩, ⟨148, true, (3019/15625)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨138, true, (114293/1000000)⟩, ⟨258, true, (90007/250000)⟩, ⟨58, true, (8343/20000)⟩, ⟨15, true, (163533/500000)⟩, ⟨48, true, (325929/1000000)⟩, ⟨13, true, (174929/500000)⟩, ⟨148, true, (3019/15625)⟩, ⟨368, true, (47629/500000)⟩, ⟨16, true, (81929/500000)⟩, ⟨236, true, (62951/500000)⟩, ⟨156, true, (31439/100000)⟩, ⟨125, true, (340419/1000000)⟩, ⟨569, true, (142747/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 3, 4, 5, 6, 7, 9, 11, 12, 14, 32, 33, 34, 35, 38, 40, 41, 42, 44, 45, 47, 49, 51, 52, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [23, 27, 10, 30, 22, 2, 16], ⟨356, true, (78003/500000)⟩⟩, ⟨.polynomial 35, [23, 2, 8, 12, 1, 26, 16], ⟨168, true, (101647/1000000)⟩⟩, ⟨.polynomial 9, [25, 34, 5, 11, 7, 27, 20], ⟨126, true, (70253/500000)⟩⟩, ⟨.polynomial 39, [12, 0, 25], ⟨123, true, (22463/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [21, 26, 12, 35, 8, 28, 10], ⟨468, true, (139943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [21, 3, 32, 13, 39, 1, 31], ⟨236, true, (125903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [21, 5, 31, 0, 39, 11, 9], ⟨16, true, (8193/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [21, 26, 27, 20, 10, 0, 35], ⟨17, true, (141067/1000000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (141067/1000000)⟩, ⟨16, true, (8193/50000)⟩, ⟨236, true, (125903/1000000)⟩, ⟨468, true, (139943/1000000)⟩, ⟨123, true, (22463/62500)⟩, ⟨126, true, (70253/500000)⟩, ⟨168, true, (101647/1000000)⟩, ⟨356, true, (78003/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [12, 24], ⟨148, true, (4831/25000)⟩⟩, ⟨.polynomial 25, [38, 36, 4], ⟨48, true, (325943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [27, 32, 3, 41, 0, 34, 1], ⟨468, true, (139949/1000000)⟩⟩, ⟨.polynomial 25, [40, 38, 0], ⟨48, true, (325949/1000000)⟩⟩]
def state29 : List Endpoint := [⟨48, true, (325949/1000000)⟩, ⟨468, true, (139949/1000000)⟩, ⟨48, true, (325943/1000000)⟩, ⟨148, true, (4831/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-325949/1000000),[])]
def factor1 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-142747/500000),[])]
def factor2 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-141067/1000000),[])]
def factor3 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (325949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((325949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (142747/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((142747/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (141067/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((141067/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(220939/500000)), ((545223/1000000),(220/251)), ((441151/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((93671/500000),(161721/250000)), ((17669/31250),(220/251)), ((715409/1000000),1), ((31/251),(275273/500000)), ((31/251),(512109/1000000)), ((702049/1000000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(441151/1000000)⟩, ⟨1,12,false,(512109/1000000)⟩, ⟨2,8,true,(93671/500000)⟩, ⟨3,9,true,(17669/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  exact coordinate_bounds p hbox hs hstate29


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmmpm
