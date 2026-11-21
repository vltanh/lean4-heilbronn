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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppmmpm

/-! The scalar contradiction of the BC/FS route BoundsRmmppmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmmpmp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-27990326627/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-96026684413/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-16129278483/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-29011191/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-104879068941/3921875000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-10447845593/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-73465499/5000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9910117315587/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 5 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 5 7 8 false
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

def seeds : List Endpoint := [⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (117570467/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (137526979/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((137526979/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (117570467/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((117570467/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6665679427/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6665679427/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133429533/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133429533/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (113473021/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-113473021/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (6131949493/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-6131949493/12500000000))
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2101204857/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpm.Stage1.terminalBox 0 2 5 false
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
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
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
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [[(1,[14, 578]), (-1,[148, 57]), (-1,[18, 457]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [41, 39, 28], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [57, 32, 55, 34, 16], ⟨356, true, (9419/62500)⟩⟩, ⟨.polynomial 2, [47, 36, 45, 37, 11], ⟨138, true, (103017/1000000)⟩⟩, ⟨.polynomial 3, [38, 29, 37, 32, 7], ⟨148, true, (2268/15625)⟩⟩, ⟨.polynomial 4, [60, 27, 53, 37, 16], ⟨357, true, (9419/62500)⟩⟩, ⟨.polynomial 5, [60, 26, 52, 38, 17], ⟨139, true, (114221/1000000)⟩⟩, ⟨.polynomial 6, [48, 29, 46, 31, 7], ⟨127, true, (70371/500000)⟩⟩, ⟨.polynomial 7, [42, 31, 38, 36, 10], ⟨146, true, (173507/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (173507/1000000)⟩, ⟨127, true, (70371/500000)⟩, ⟨139, true, (114221/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨148, true, (2268/15625)⟩, ⟨138, true, (103017/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨245, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [43, 54, 0, 61, 39, 59, 18], ⟨346, true, (27931/250000)⟩⟩, ⟨.polynomial 9, [64, 48, 40, 68, 63, 49, 17], ⟨16, true, (97733/1000000)⟩⟩, ⟨.polynomial 10, [43, 67, 60, 54, 65, 49, 26], ⟨126, true, (11561/100000)⟩⟩, ⟨.polynomial 11, [70, 42, 50, 66, 68, 44, 18], ⟨56, true, (138693/1000000)⟩⟩, ⟨.polynomial 12, [64, 9, 58, 47, 63, 43, 27], ⟨468, true, (58767/500000)⟩⟩, ⟨.polynomial 13, [1, 10, 59, 46, 61, 44, 28], ⟨568, true, (135869/1000000)⟩⟩, ⟨.polynomial 14, [13, 45, 53, 49, 55, 47, 21], ⟨456, true, (179729/1000000)⟩⟩, ⟨.polynomial 15, [75, 38, 57, 64, 73, 42, 28], ⟨257, true, (26633/250000)⟩⟩]
def state1 : List Endpoint := [⟨257, true, (26633/250000)⟩, ⟨456, true, (179729/1000000)⟩, ⟨568, true, (135869/1000000)⟩, ⟨468, true, (58767/500000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨126, true, (11561/100000)⟩, ⟨16, true, (97733/1000000)⟩, ⟨346, true, (27931/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 6, 47], ⟨13, true, (283733/1000000)⟩⟩, ⟨.polynomial 17, [69, 63, 4], ⟨48, true, (151767/500000)⟩⟩, ⟨.polynomial 18, [6, 64, 4], ⟨58, true, (183781/500000)⟩⟩, ⟨.polynomial 19, [63, 58, 17], ⟨235, true, (5261/15625)⟩⟩, ⟨.polynomial 20, [64, 9, 51], ⟨123, true, (30161/100000)⟩⟩, ⟨.polynomial 21, [62, 60, 6], ⟨245, true, (365729/1000000)⟩⟩, ⟨.polynomial 22, [6, 15, 45], ⟨125, true, (170137/500000)⟩⟩, ⟨.polynomial 23, [62, 60, 9], ⟨258, true, (321869/1000000)⟩⟩]
def state2 : List Endpoint := [⟨258, true, (321869/1000000)⟩, ⟨125, true, (170137/500000)⟩, ⟨245, true, (365729/1000000)⟩, ⟨123, true, (30161/100000)⟩, ⟨235, true, (5261/15625)⟩, ⟨58, true, (183781/500000)⟩, ⟨48, true, (151767/500000)⟩, ⟨13, true, (283733/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 24], ⟨16, true, (6411/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [42, 16, 77, 79, 75, 58, 54], ⟨156, true, (76857/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [43, 17, 78, 80, 75, 21, 53], ⟨567, true, (49747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [43, 25, 15, 81, 74, 21, 48], ⟨169, true, (96357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [43, 59, 3, 82, 10, 62, 24], ⟨468, true, (26003/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [44, 60, 4, 83, 10, 61, 51], ⟨568, true, (78949/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [41, 0, 76, 18, 91, 10, 73], ⟨236, true, (59429/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [39, 29, 70, 0, 89, 14, 81], ⟨16, true, (36479/250000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (36479/250000)⟩, ⟨236, true, (59429/500000)⟩, ⟨568, true, (78949/500000)⟩, ⟨468, true, (26003/200000)⟩, ⟨169, true, (96357/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (76857/250000)⟩, ⟨16, true, (6411/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [39, 63, 21, 1, 10, 68, 61], ⟨456, true, (4641/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [40, 64, 22, 2, 9, 65, 55], ⟨568, true, (158747/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [40, 1, 73, 75, 42, 70], ⟨356, false, (533363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [40, 27, 24, 76, 78, 69, 32], ⟨368, true, (47031/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 56, 66, 31, 19, 86, 83], ⟨17, true, (139529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [39, 57, 67, 32, 16, 14, 75], ⟨127, true, (29861/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [40, 58, 68, 33, 69, 12, 10], ⟨167, true, (24031/200000)⟩⟩, ⟨.polynomial 25, [21, 49], ⟨148, true, (89981/500000)⟩⟩]
def state4 : List Endpoint := [⟨148, true, (89981/500000)⟩, ⟨167, true, (24031/200000)⟩, ⟨127, true, (29861/200000)⟩, ⟨17, true, (139529/1000000)⟩, ⟨368, true, (47031/500000)⟩, ⟨356, false, (533363/1000000)⟩, ⟨568, true, (158747/1000000)⟩, ⟨456, true, (4641/25000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨148, true, (89981/500000)⟩, ⟨167, true, (24031/200000)⟩, ⟨127, true, (29861/200000)⟩, ⟨17, true, (139529/1000000)⟩, ⟨368, true, (47031/500000)⟩, ⟨356, false, (533363/1000000)⟩, ⟨568, true, (158747/1000000)⟩, ⟨456, true, (4641/25000)⟩, ⟨16, true, (36479/250000)⟩, ⟨236, true, (59429/500000)⟩, ⟨468, true, (26003/200000)⟩, ⟨567, true, (49747/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 24, 28, 35, 42, 43, 45, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 83, 86, 87, 89, 92, 93, 94, 96, 97, 98, 100, 101] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [51, 8, 36], ⟨13, true, (82979/250000)⟩⟩, ⟨.polynomial 27, [50, 47, 11], ⟨48, true, (63203/200000)⟩⟩, ⟨.polynomial 28, [50, 5, 32], ⟨15, true, (325529/1000000)⟩⟩, ⟨.polynomial 29, [16, 49, 9], ⟨58, true, (9761/25000)⟩⟩, ⟨.polynomial 30, [12, 50, 32], ⟨18, true, (82979/250000)⟩⟩, ⟨.polynomial 0, [49, 48, 12], ⟨245, true, (9291/25000)⟩⟩, ⟨.polynomial 31, [18, 8, 36], ⟨125, true, (348837/1000000)⟩⟩, ⟨.polynomial 32, [50, 48, 13], ⟨258, true, (344747/1000000)⟩⟩]
def state5 : List Endpoint := [⟨258, true, (344747/1000000)⟩, ⟨125, true, (348837/1000000)⟩, ⟨245, true, (9291/25000)⟩, ⟨18, true, (82979/250000)⟩, ⟨58, true, (9761/25000)⟩, ⟨15, true, (325529/1000000)⟩, ⟨48, true, (63203/200000)⟩, ⟨13, true, (82979/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [38, 19, 9], ⟨156, true, (312649/1000000)⟩⟩, ⟨.polynomial 34, [47, 13, 46, 45, 14], ⟨138, true, (21993/200000)⟩⟩, ⟨.polynomial 35, [9, 44, 7, 50, 26], ⟨14, true, (68389/250000)⟩⟩, ⟨.polynomial 7, [51, 2, 47, 45, 27], ⟨146, true, (190863/1000000)⟩⟩, ⟨.polynomial 8, [52, 58, 0, 62, 48, 10, 33], ⟨346, true, (118439/1000000)⟩⟩, ⟨.polynomial 36, [51, 59, 4, 63, 49, 9, 34], ⟨356, true, (38123/250000)⟩⟩, ⟨.polynomial 37, [50, 6, 18, 7, 4, 57, 33], ⟨168, true, (12467/125000)⟩⟩, ⟨.polynomial 10, [53, 68, 12, 24, 14, 58, 40], ⟨126, true, (27153/200000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (27153/200000)⟩, ⟨168, true, (12467/125000)⟩, ⟨356, true, (38123/250000)⟩, ⟨346, true, (118439/1000000)⟩, ⟨146, true, (190863/1000000)⟩, ⟨14, true, (68389/250000)⟩, ⟨138, true, (21993/200000)⟩, ⟨156, true, (312649/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 14, [10, 52, 59, 56, 60, 54, 34], ⟨456, true, (190979/1000000)⟩⟩, ⟨.polynomial 38, [72, 8, 6, 60, 71, 0, 34], ⟨56, true, (148809/1000000)⟩⟩, ⟨.polynomial 39, [18, 66, 13, 51, 16, 48, 40], ⟨578, true, (102251/1000000)⟩⟩, ⟨.polynomial 40, [51, 22, 15, 50, 17, 49, 42], ⟨178, true, (114023/1000000)⟩⟩, ⟨.polynomial 20, [29, 4, 56], ⟨123, true, (347623/1000000)⟩⟩, ⟨.polynomial 21, [65, 64, 4], ⟨245, true, (376979/1000000)⟩⟩, ⟨.polynomial 41, [52, 3, 2], ⟨158, true, (154637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 10, 72, 74, 20, 61, 57], ⟨156, true, (314097/1000000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (314097/1000000)⟩, ⟨158, true, (154637/500000)⟩, ⟨245, true, (376979/1000000)⟩, ⟨123, true, (347623/1000000)⟩, ⟨178, true, (114023/1000000)⟩, ⟨578, true, (102251/1000000)⟩, ⟨56, true, (148809/1000000)⟩, ⟨456, true, (190979/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [48, 60, 32, 75, 22, 63, 24], ⟨468, true, (136679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 10, 71, 33, 81, 4, 70], ⟨236, true, (124447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [45, 12, 69, 0, 80, 25, 23], ⟨16, true, (80469/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 63, 11, 1, 19, 64, 4], ⟨568, true, (84627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 16, 12, 72, 73, 67, 18], ⟨368, true, (237/2500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 58, 64, 43, 28, 26, 76], ⟨17, true, (151227/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [45, 59, 65, 44, 9, 23, 72], ⟨127, true, (31209/200000)⟩⟩, ⟨.polynomial 25, [29, 52], ⟨148, true, (93681/500000)⟩⟩]
def state8 : List Endpoint := [⟨148, true, (93681/500000)⟩, ⟨127, true, (31209/200000)⟩, ⟨17, true, (151227/1000000)⟩, ⟨368, true, (237/2500)⟩, ⟨568, true, (84627/500000)⟩, ⟨16, true, (80469/500000)⟩, ⟨236, true, (124447/1000000)⟩, ⟨468, true, (136679/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨148, true, (93681/500000)⟩, ⟨127, true, (31209/200000)⟩, ⟨17, true, (151227/1000000)⟩, ⟨368, true, (237/2500)⟩, ⟨568, true, (84627/500000)⟩, ⟨16, true, (80469/500000)⟩, ⟨236, true, (124447/1000000)⟩, ⟨468, true, (136679/1000000)⟩, ⟨156, true, (314097/1000000)⟩, ⟨245, true, (376979/1000000)⟩, ⟨56, true, (148809/1000000)⟩, ⟨126, true, (27153/200000)⟩, ⟨168, true, (12467/125000)⟩, ⟨567, true, (49747/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 16, 17, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [51, 5, 36], ⟨13, true, (173469/500000)⟩⟩, ⟨.polynomial 27, [50, 47, 8], ⟨48, true, (322679/1000000)⟩⟩, ⟨.polynomial 28, [50, 4, 32], ⟨15, true, (337227/1000000)⟩⟩, ⟨.polynomial 29, [13, 49, 7], ⟨58, true, (411063/1000000)⟩⟩, ⟨.polynomial 30, [9, 50, 16], ⟨18, true, (176837/500000)⟩⟩, ⟨.polynomial 42, [11, 16, 41], ⟨123, true, (88303/250000)⟩⟩, ⟨.polynomial 31, [20, 7, 36], ⟨125, true, (355577/1000000)⟩⟩, ⟨.polynomial 32, [50, 48, 11], ⟨258, true, (177627/500000)⟩⟩]
def state9 : List Endpoint := [⟨258, true, (177627/500000)⟩, ⟨125, true, (355577/1000000)⟩, ⟨123, true, (88303/250000)⟩, ⟨18, true, (176837/500000)⟩, ⟨58, true, (411063/1000000)⟩, ⟨15, true, (337227/1000000)⟩, ⟨48, true, (322679/1000000)⟩, ⟨13, true, (173469/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 2, [2, 47, 53, 48, 29], ⟨138, true, (4539/40000)⟩⟩, ⟨.polynomial 35, [8, 43, 6, 49, 26], ⟨14, true, (71093/250000)⟩⟩, ⟨.polynomial 7, [50, 18, 46, 44, 27], ⟨146, true, (19161/100000)⟩⟩, ⟨.polynomial 8, [51, 57, 0, 61, 47, 9, 33], ⟨346, true, (59677/500000)⟩⟩, ⟨.polynomial 36, [50, 58, 20, 62, 48, 8, 34], ⟨356, true, (77609/500000)⟩⟩, ⟨.polynomial 37, [49, 5, 16, 6, 4, 56, 33], ⟨168, true, (51329/500000)⟩⟩, ⟨.polynomial 10, [52, 67, 11, 20, 13, 57, 40], ⟨126, true, (17637/125000)⟩⟩, ⟨.polynomial 14, [24, 51, 58, 55, 59, 53, 34], ⟨456, true, (191731/1000000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (191731/1000000)⟩, ⟨126, true, (17637/125000)⟩, ⟨168, true, (51329/500000)⟩, ⟨356, true, (77609/500000)⟩, ⟨346, true, (59677/500000)⟩, ⟨146, true, (19161/100000)⟩, ⟨14, true, (71093/250000)⟩, ⟨138, true, (4539/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 38, [71, 24, 6, 59, 70, 0, 34], ⟨56, true, (75249/500000)⟩⟩, ⟨.polynomial 39, [17, 65, 12, 50, 15, 47, 40], ⟨578, true, (4267/40000)⟩⟩, ⟨.polynomial 40, [50, 20, 14, 49, 16, 48, 42], ⟨178, true, (59639/500000)⟩⟩, ⟨.polynomial 20, [25, 4, 55], ⟨123, true, (358543/1000000)⟩⟩, ⟨.polynomial 21, [64, 63, 4], ⟨245, true, (377731/1000000)⟩⟩, ⟨.polynomial 41, [51, 3, 2], ⟨158, true, (318953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [49, 10, 71, 73, 19, 60, 56], ⟨156, true, (157919/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [48, 59, 28, 74, 21, 62, 23], ⟨468, true, (138661/1000000)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (138661/1000000)⟩, ⟨156, true, (157919/500000)⟩, ⟨158, true, (318953/1000000)⟩, ⟨245, true, (377731/1000000)⟩, ⟨123, true, (358543/1000000)⟩, ⟨178, true, (59639/500000)⟩, ⟨578, true, (4267/40000)⟩, ⟨56, true, (75249/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [46, 10, 70, 29, 80, 4, 69], ⟨236, true, (31449/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [45, 12, 68, 0, 79, 24, 22], ⟨16, true, (41291/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 62, 11, 1, 18, 63, 4], ⟨568, true, (173021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 16, 12, 71, 72, 66, 18], ⟨368, true, (23793/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 57, 63, 43, 27, 25, 75], ⟨17, true, (154527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [45, 58, 64, 44, 9, 22, 71], ⟨127, true, (158227/1000000)⟩⟩, ⟨.polynomial 25, [28, 52], ⟨148, true, (191313/1000000)⟩⟩, ⟨.polynomial 26, [82, 5, 67], ⟨13, true, (87791/250000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (87791/250000)⟩, ⟨148, true, (191313/1000000)⟩, ⟨127, true, (158227/1000000)⟩, ⟨17, true, (154527/1000000)⟩, ⟨368, true, (23793/250000)⟩, ⟨568, true, (173021/1000000)⟩, ⟨16, true, (41291/250000)⟩, ⟨236, true, (31449/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [81, 78, 8], ⟨48, true, (324661/1000000)⟩⟩, ⟨.polynomial 28, [81, 4, 63], ⟨15, true, (340527/1000000)⟩⟩, ⟨.polynomial 29, [17, 80, 7], ⟨58, true, (416519/1000000)⟩⟩, ⟨.polynomial 30, [9, 81, 21], ⟨18, true, (180411/500000)⟩⟩, ⟨.polynomial 42, [11, 21, 72], ⟨123, true, (89973/250000)⟩⟩, ⟨.polynomial 31, [51, 7, 67], ⟨125, true, (357759/1000000)⟩⟩, ⟨.polynomial 32, [81, 79, 11], ⟨258, true, (359021/1000000)⟩⟩, ⟨.polynomial 2, [2, 78, 84, 79, 60], ⟨138, true, (7151/62500)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (7151/62500)⟩, ⟨258, true, (359021/1000000)⟩, ⟨125, true, (357759/1000000)⟩, ⟨123, true, (89973/250000)⟩, ⟨18, true, (180411/500000)⟩, ⟨58, true, (416519/1000000)⟩, ⟨15, true, (340527/1000000)⟩, ⟨48, true, (324661/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨138, true, (7151/62500)⟩, ⟨258, true, (359021/1000000)⟩, ⟨125, true, (357759/1000000)⟩, ⟨18, true, (180411/500000)⟩, ⟨58, true, (416519/1000000)⟩, ⟨15, true, (340527/1000000)⟩, ⟨48, true, (324661/1000000)⟩, ⟨13, true, (87791/250000)⟩, ⟨148, true, (191313/1000000)⟩, ⟨17, true, (154527/1000000)⟩, ⟨368, true, (23793/250000)⟩, ⟨16, true, (41291/250000)⟩, ⟨236, true, (31449/250000)⟩, ⟨156, true, (157919/500000)⟩, ⟨245, true, (377731/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [7, 36, 5, 42, 19], ⟨14, true, (287419/1000000)⟩⟩, ⟨.polynomial 7, [43, 14, 39, 37, 20], ⟨146, true, (48127/250000)⟩⟩, ⟨.polynomial 8, [44, 50, 0, 54, 40, 8, 26], ⟨346, true, (11971/100000)⟩⟩, ⟨.polynomial 36, [43, 51, 16, 55, 41, 7, 27], ⟨356, true, (156107/1000000)⟩⟩, ⟨.polynomial 37, [42, 5, 14, 6, 4, 49, 26], ⟨168, true, (103691/1000000)⟩⟩, ⟨.polynomial 10, [45, 60, 10, 17, 12, 50, 33], ⟨126, true, (142537/1000000)⟩⟩, ⟨.polynomial 14, [20, 44, 51, 48, 52, 46, 27], ⟨456, true, (191837/1000000)⟩⟩, ⟨.polynomial 38, [64, 20, 6, 52, 63, 0, 27], ⟨56, true, (75693/500000)⟩⟩]
def state14 : List Endpoint := [⟨56, true, (75693/500000)⟩, ⟨456, true, (191837/1000000)⟩, ⟨126, true, (142537/1000000)⟩, ⟨168, true, (103691/1000000)⟩, ⟨356, true, (156107/1000000)⟩, ⟨346, true, (11971/100000)⟩, ⟨146, true, (48127/250000)⟩, ⟨14, true, (287419/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [16, 58, 11, 43, 14, 40, 33], ⟨578, true, (108291/1000000)⟩⟩, ⟨.polynomial 40, [43, 18, 13, 42, 15, 41, 35], ⟨178, true, (4829/40000)⟩⟩, ⟨.polynomial 20, [22, 4, 48], ⟨123, true, (361333/1000000)⟩⟩, ⟨.polynomial 21, [57, 56, 4], ⟨245, true, (377837/1000000)⟩⟩, ⟨.polynomial 41, [44, 3, 2], ⟨158, true, (10063/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [42, 10, 64, 66, 18, 53, 49], ⟨156, true, (316341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [41, 52, 25, 67, 20, 55, 22], ⟨468, true, (139497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [39, 10, 63, 26, 73, 4, 62], ⟨236, true, (126141/1000000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (126141/1000000)⟩, ⟨468, true, (139497/1000000)⟩, ⟨156, true, (316341/1000000)⟩, ⟨158, true, (10063/31250)⟩, ⟨245, true, (377837/1000000)⟩, ⟨123, true, (361333/1000000)⟩, ⟨178, true, (4829/40000)⟩, ⟨578, true, (108291/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [38, 12, 61, 0, 72, 23, 21], ⟨16, true, (166351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [38, 55, 11, 1, 18, 56, 4], ⟨568, true, (10891/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 16, 12, 64, 65, 59, 18], ⟨368, true, (11909/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [37, 50, 56, 36, 26, 24, 68], ⟨17, true, (2429/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [38, 51, 57, 37, 9, 22, 64], ⟨127, true, (158841/1000000)⟩⟩, ⟨.polynomial 25, [27, 45], ⟨148, true, (24061/125000)⟩⟩, ⟨.polynomial 26, [75, 5, 60], ⟨13, true, (352351/1000000)⟩⟩, ⟨.polynomial 27, [74, 71, 8], ⟨48, true, (325497/1000000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (325497/1000000)⟩, ⟨13, true, (352351/1000000)⟩, ⟨148, true, (24061/125000)⟩, ⟨127, true, (158841/1000000)⟩, ⟨17, true, (2429/15625)⟩, ⟨368, true, (11909/125000)⟩, ⟨568, true, (10891/62500)⟩, ⟨16, true, (166351/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [74, 4, 56], ⟨15, true, (21341/62500)⟩⟩, ⟨.polynomial 29, [17, 73, 7], ⟨58, true, (209321/500000)⟩⟩, ⟨.polynomial 30, [9, 74, 21], ⟨18, true, (181521/500000)⟩⟩, ⟨.polynomial 42, [11, 21, 65], ⟨123, true, (180839/500000)⟩⟩, ⟨.polynomial 31, [44, 7, 60], ⟨125, true, (358373/1000000)⟩⟩, ⟨.polynomial 32, [74, 72, 11], ⟨258, true, (5629/15625)⟩⟩, ⟨.polynomial 2, [2, 71, 77, 72, 53], ⟨138, true, (28667/250000)⟩⟩, ⟨.polynomial 35, [8, 67, 6, 73, 50], ⟨14, true, (72069/250000)⟩⟩]
def state17 : List Endpoint := [⟨14, true, (72069/250000)⟩, ⟨138, true, (28667/250000)⟩, ⟨258, true, (5629/15625)⟩, ⟨125, true, (358373/1000000)⟩, ⟨123, true, (180839/500000)⟩, ⟨18, true, (181521/500000)⟩, ⟨58, true, (209321/500000)⟩, ⟨15, true, (21341/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [74, 18, 70, 68, 51], ⟨146, true, (192767/1000000)⟩⟩, ⟨.polynomial 8, [75, 81, 0, 85, 71, 9, 57], ⟨346, true, (23969/200000)⟩⟩, ⟨.polynomial 36, [74, 82, 20, 86, 72, 8, 58], ⟨356, true, (9777/62500)⟩⟩, ⟨.polynomial 37, [73, 5, 16, 6, 4, 80, 57], ⟨168, true, (13/125)⟩⟩, ⟨.polynomial 10, [76, 91, 11, 20, 13, 81, 64], ⟨126, true, (142931/1000000)⟩⟩, ⟨.polynomial 14, [25, 75, 82, 79, 83, 77, 58], ⟨456, true, (47963/250000)⟩⟩, ⟨.polynomial 38, [95, 24, 6, 83, 94, 0, 58], ⟨56, true, (151639/1000000)⟩⟩, ⟨.polynomial 39, [17, 89, 12, 74, 15, 71, 64], ⟨578, true, (108813/1000000)⟩⟩]
def state18 : List Endpoint := [⟨578, true, (108813/1000000)⟩, ⟨56, true, (151639/1000000)⟩, ⟨456, true, (47963/250000)⟩, ⟨126, true, (142931/1000000)⟩, ⟨168, true, (13/125)⟩, ⟨356, true, (9777/62500)⟩, ⟨346, true, (23969/200000)⟩, ⟨146, true, (192767/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨578, true, (108813/1000000)⟩, ⟨56, true, (151639/1000000)⟩, ⟨456, true, (47963/250000)⟩, ⟨126, true, (142931/1000000)⟩, ⟨168, true, (13/125)⟩, ⟨356, true, (9777/62500)⟩, ⟨346, true, (23969/200000)⟩, ⟨146, true, (192767/1000000)⟩, ⟨138, true, (28667/250000)⟩, ⟨258, true, (5629/15625)⟩, ⟨125, true, (358373/1000000)⟩, ⟨58, true, (209321/500000)⟩, ⟨15, true, (21341/62500)⟩, ⟨48, true, (325497/1000000)⟩, ⟨13, true, (352351/1000000)⟩, ⟨148, true, (24061/125000)⟩, ⟨17, true, (2429/15625)⟩, ⟨16, true, (166351/1000000)⟩, ⟨236, true, (126141/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 20, 23, 24, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [38, 16, 11, 37, 13, 36, 30], ⟨178, true, (121249/1000000)⟩⟩, ⟨.polynomial 20, [19, 4, 43], ⟨123, true, (45259/125000)⟩⟩, ⟨.polynomial 21, [52, 51, 4], ⟨245, true, (94463/250000)⟩⟩, ⟨.polynomial 41, [39, 3, 2], ⟨158, true, (161531/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [37, 10, 59, 61, 16, 48, 44], ⟨156, true, (158243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [36, 47, 22, 62, 18, 50, 20], ⟨468, true, (6989/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 10, 58, 23, 68, 4, 57], ⟨236, true, (15779/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [33, 12, 56, 0, 67, 21, 19], ⟨16, true, (166683/1000000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (166683/1000000)⟩, ⟨236, true, (15779/125000)⟩, ⟨468, true, (6989/50000)⟩, ⟨156, true, (158243/500000)⟩, ⟨158, true, (161531/500000)⟩, ⟨245, true, (94463/250000)⟩, ⟨123, true, (45259/125000)⟩, ⟨178, true, (121249/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [33, 50, 11, 1, 17, 51, 4], ⟨568, true, (174661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [33, 16, 12, 59, 60, 54, 17], ⟨368, true, (95299/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [32, 45, 51, 31, 24, 22, 63], ⟨17, true, (77859/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [33, 46, 52, 32, 9, 21, 59], ⟨127, true, (4969/31250)⟩⟩, ⟨.polynomial 25, [25, 40], ⟨148, true, (24123/125000)⟩⟩, ⟨.polynomial 26, [70, 5, 55], ⟨13, true, (352683/1000000)⟩⟩, ⟨.polynomial 27, [69, 66, 8], ⟨48, true, (16289/50000)⟩⟩, ⟨.polynomial 28, [69, 4, 51], ⟨15, true, (170859/500000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (170859/500000)⟩, ⟨48, true, (16289/50000)⟩, ⟨13, true, (352683/1000000)⟩, ⟨148, true, (24123/125000)⟩, ⟨127, true, (4969/31250)⟩, ⟨17, true, (77859/500000)⟩, ⟨368, true, (95299/1000000)⟩, ⟨568, true, (174661/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [17, 68, 7], ⟨58, true, (4193/10000)⟩⟩, ⟨.polynomial 30, [9, 69, 21], ⟨18, true, (363683/1000000)⟩⟩, ⟨.polynomial 42, [11, 21, 60], ⟨123, true, (362163/1000000)⟩⟩, ⟨.polynomial 31, [39, 7, 55], ⟨125, true, (17927/50000)⟩⟩, ⟨.polynomial 32, [69, 67, 11], ⟨258, true, (360661/1000000)⟩⟩, ⟨.polynomial 2, [2, 66, 72, 67, 48], ⟨138, true, (7171/62500)⟩⟩, ⟨.polynomial 35, [8, 62, 6, 68, 45], ⟨14, true, (288517/1000000)⟩⟩, ⟨.polynomial 7, [69, 18, 65, 63, 46], ⟨146, true, (96421/500000)⟩⟩]
def state21 : List Endpoint := [⟨146, true, (96421/500000)⟩, ⟨14, true, (288517/1000000)⟩, ⟨138, true, (7171/62500)⟩, ⟨258, true, (360661/1000000)⟩, ⟨125, true, (17927/50000)⟩, ⟨123, true, (362163/1000000)⟩, ⟨18, true, (363683/1000000)⟩, ⟨58, true, (4193/10000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 8, [70, 76, 0, 80, 66, 9, 52], ⟨346, true, (119889/1000000)⟩⟩, ⟨.polynomial 36, [69, 77, 20, 81, 67, 8, 53], ⟨356, true, (156531/1000000)⟩⟩, ⟨.polynomial 37, [68, 5, 16, 6, 4, 75, 52], ⟨168, true, (26023/250000)⟩⟩, ⟨.polynomial 10, [71, 86, 11, 20, 13, 76, 59], ⟨126, true, (143039/1000000)⟩⟩, ⟨.polynomial 14, [25, 70, 77, 74, 78, 72, 53], ⟨456, true, (95927/500000)⟩⟩, ⟨.polynomial 38, [90, 24, 6, 78, 89, 0, 53], ⟨56, true, (151711/1000000)⟩⟩, ⟨.polynomial 39, [17, 84, 12, 69, 15, 66, 59], ⟨578, true, (108989/1000000)⟩⟩, ⟨.polynomial 40, [69, 20, 14, 68, 16, 67, 61], ⟨178, true, (121411/1000000)⟩⟩]
def state22 : List Endpoint := [⟨178, true, (121411/1000000)⟩, ⟨578, true, (108989/1000000)⟩, ⟨56, true, (151711/1000000)⟩, ⟨456, true, (95927/500000)⟩, ⟨126, true, (143039/1000000)⟩, ⟨168, true, (26023/250000)⟩, ⟨356, true, (156531/1000000)⟩, ⟨346, true, (119889/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨178, true, (121411/1000000)⟩, ⟨578, true, (108989/1000000)⟩, ⟨56, true, (151711/1000000)⟩, ⟨456, true, (95927/500000)⟩, ⟨126, true, (143039/1000000)⟩, ⟨168, true, (26023/250000)⟩, ⟨356, true, (156531/1000000)⟩, ⟨346, true, (119889/1000000)⟩, ⟨146, true, (96421/500000)⟩, ⟨138, true, (7171/62500)⟩, ⟨258, true, (360661/1000000)⟩, ⟨125, true, (17927/50000)⟩, ⟨15, true, (170859/500000)⟩, ⟨48, true, (16289/50000)⟩, ⟨13, true, (352683/1000000)⟩, ⟨148, true, (24123/125000)⟩, ⟨16, true, (166683/1000000)⟩, ⟨236, true, (15779/125000)⟩, ⟨567, true, (49747/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 17, 18, 19, 24, 25, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [17, 4, 41], ⟨123, true, (362271/1000000)⟩⟩, ⟨.polynomial 41, [36, 2, 1], ⟨158, true, (1617/5000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [34, 9, 56, 58, 14, 45, 41], ⟨156, true, (316527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [33, 44, 19, 59, 16, 47, 18], ⟨468, true, (13989/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [31, 9, 55, 20, 65, 3, 54], ⟨236, true, (126257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [30, 11, 53, 0, 64, 19, 17], ⟨16, true, (20847/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [30, 47, 10, 1, 16, 48, 4], ⟨568, true, (21849/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [30, 15, 11, 56, 57, 51, 16], ⟨368, true, (47653/500000)⟩⟩]
def state23 : List Endpoint := [⟨368, true, (47653/500000)⟩, ⟨568, true, (21849/125000)⟩, ⟨16, true, (20847/125000)⟩, ⟨236, true, (126257/1000000)⟩, ⟨468, true, (13989/100000)⟩, ⟨156, true, (316527/1000000)⟩, ⟨158, true, (1617/5000)⟩, ⟨123, true, (362271/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [29, 42, 48, 28, 22, 20, 60], ⟨17, true, (155791/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [30, 43, 49, 29, 8, 20, 56], ⟨127, true, (159053/1000000)⟩⟩, ⟨.polynomial 25, [23, 37], ⟨148, true, (3018/15625)⟩⟩, ⟨.polynomial 26, [67, 5, 52], ⟨13, true, (44097/125000)⟩⟩, ⟨.polynomial 27, [66, 63, 8], ⟨48, true, (32589/100000)⟩⟩, ⟨.polynomial 28, [66, 4, 48], ⟨15, true, (341791/1000000)⟩⟩, ⟨.polynomial 29, [16, 65, 7], ⟨58, true, (419503/1000000)⟩⟩, ⟨.polynomial 30, [9, 66, 20], ⟨18, true, (90967/250000)⟩⟩]
def state24 : List Endpoint := [⟨18, true, (90967/250000)⟩, ⟨58, true, (419503/1000000)⟩, ⟨15, true, (341791/1000000)⟩, ⟨48, true, (32589/100000)⟩, ⟨13, true, (44097/125000)⟩, ⟨148, true, (3018/15625)⟩, ⟨127, true, (159053/1000000)⟩, ⟨17, true, (155791/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [11, 20, 57], ⟨123, true, (45287/125000)⟩⟩, ⟨.polynomial 31, [36, 7, 52], ⟨125, true, (71717/200000)⟩⟩, ⟨.polynomial 32, [66, 64, 11], ⟨258, true, (45099/125000)⟩⟩, ⟨.polynomial 2, [2, 63, 69, 64, 45], ⟨138, true, (22951/200000)⟩⟩, ⟨.polynomial 35, [8, 59, 6, 65, 42], ⟨14, true, (36073/125000)⟩⟩, ⟨.polynomial 7, [66, 18, 62, 60, 43], ⟨146, true, (192863/1000000)⟩⟩, ⟨.polynomial 8, [67, 73, 0, 77, 63, 9, 49], ⟨346, true, (59953/500000)⟩⟩, ⟨.polynomial 36, [66, 74, 20, 78, 64, 8, 50], ⟨356, true, (156561/1000000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (156561/1000000)⟩, ⟨346, true, (59953/500000)⟩, ⟨146, true, (192863/1000000)⟩, ⟨14, true, (36073/125000)⟩, ⟨138, true, (22951/200000)⟩, ⟨258, true, (45099/125000)⟩, ⟨125, true, (71717/200000)⟩, ⟨123, true, (45287/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [65, 5, 16, 6, 4, 72, 49], ⟨168, true, (2603/25000)⟩⟩, ⟨.polynomial 10, [68, 83, 11, 20, 13, 73, 56], ⟨126, true, (143069/1000000)⟩⟩, ⟨.polynomial 38, [86, 23, 5, 74, 85, 29, 49], ⟨56, true, (151731/1000000)⟩⟩, ⟨.polynomial 39, [16, 80, 11, 65, 14, 62, 55], ⟨578, true, (54523/500000)⟩⟩, ⟨.polynomial 40, [65, 19, 13, 64, 15, 63, 57], ⟨178, true, (121463/1000000)⟩⟩, ⟨.polynomial 20, [24, 3, 70], ⟨123, true, (181163/500000)⟩⟩, ⟨.polynomial 41, [65, 2, 1], ⟨158, true, (323509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [63, 8, 85, 87, 17, 74, 70], ⟨156, true, (316539/1000000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (316539/1000000)⟩, ⟨158, true, (323509/1000000)⟩, ⟨123, true, (181163/500000)⟩, ⟨178, true, (121463/1000000)⟩, ⟨578, true, (54523/500000)⟩, ⟨56, true, (151731/1000000)⟩, ⟨126, true, (143069/1000000)⟩, ⟨168, true, (2603/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨156, true, (316539/1000000)⟩, ⟨158, true, (323509/1000000)⟩, ⟨123, true, (181163/500000)⟩, ⟨56, true, (151731/1000000)⟩, ⟨126, true, (143069/1000000)⟩, ⟨168, true, (2603/25000)⟩, ⟨356, true, (156561/1000000)⟩, ⟨146, true, (192863/1000000)⟩, ⟨138, true, (22951/200000)⟩, ⟨258, true, (45099/125000)⟩, ⟨125, true, (71717/200000)⟩, ⟨15, true, (341791/1000000)⟩, ⟨13, true, (44097/125000)⟩, ⟨16, true, (20847/125000)⟩, ⟨567, true, (49747/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 5, 6, 7, 8, 10, 12, 13, 14, 18, 20, 26, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 65, 66, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [23, 5, 40, 13, 48, 2, 39], ⟨236, true, (126263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [22, 7, 38, 0, 48, 13, 12], ⟨16, true, (83401/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [22, 32, 6, 1, 11, 33, 3], ⟨568, true, (174833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [22, 10, 7, 41, 42, 36, 11], ⟨368, true, (23827/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [21, 31, 33, 20, 16, 15, 45], ⟨17, true, (38953/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [22, 32, 34, 21, 7, 15, 41], ⟨127, true, (31813/200000)⟩⟩, ⟨.polynomial 26, [50, 4, 36], ⟨13, true, (176401/500000)⟩⟩, ⟨.polynomial 28, [49, 2, 35], ⟨15, true, (85453/250000)⟩⟩]
def state27 : List Endpoint := [⟨15, true, (85453/250000)⟩, ⟨13, true, (176401/500000)⟩, ⟨127, true, (31813/200000)⟩, ⟨17, true, (38953/250000)⟩, ⟨368, true, (23827/250000)⟩, ⟨568, true, (174833/1000000)⟩, ⟨16, true, (83401/500000)⟩, ⟨236, true, (126263/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 29, [11, 48, 5], ⟨58, true, (104891/250000)⟩⟩, ⟨.polynomial 42, [8, 13, 39], ⟨123, true, (90583/250000)⟩⟩, ⟨.polynomial 31, [25, 4, 38], ⟨125, true, (358597/1000000)⟩⟩, ⟨.polynomial 32, [48, 46, 8], ⟨258, true, (360833/1000000)⟩⟩, ⟨.polynomial 2, [2, 45, 51, 46, 34], ⟨138, true, (2869/25000)⟩⟩, ⟨.polynomial 36, [45, 53, 13, 56, 43, 4, 36], ⟨356, true, (15657/100000)⟩⟩, ⟨.polynomial 37, [44, 2, 10, 3, 1, 51, 35], ⟨168, true, (1627/15625)⟩⟩, ⟨.polynomial 10, [47, 61, 7, 14, 8, 52, 40], ⟨126, true, (143077/1000000)⟩⟩]
def state28 : List Endpoint := [⟨126, true, (143077/1000000)⟩, ⟨168, true, (1627/15625)⟩, ⟨356, true, (15657/100000)⟩, ⟨138, true, (2869/25000)⟩, ⟨258, true, (360833/1000000)⟩, ⟨125, true, (358597/1000000)⟩, ⟨123, true, (90583/250000)⟩, ⟨58, true, (104891/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨126, true, (143077/1000000)⟩, ⟨168, true, (1627/15625)⟩, ⟨356, true, (15657/100000)⟩, ⟨125, true, (358597/1000000)⟩, ⟨15, true, (85453/250000)⟩, ⟨13, true, (176401/500000)⟩, ⟨16, true, (83401/500000)⟩, ⟨236, true, (126263/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 5, 8, 9, 14, 15, 30, 31, 32, 33, 34, 37, 39, 40, 42, 43, 44, 45, 46, 52, 53, 55, 56, 57, 58, 60, 61, 63, 64] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [28, 16, 4, 19, 5, 17, 12], ⟨79, true, (16347/125000)⟩⟩, ⟨.polynomial 20, [8, 1, 21], ⟨123, true, (18117/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [17, 22, 8, 29, 1, 21, 18], ⟨679, true, (98323/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [17, 4, 27, 9, 33, 1, 26], ⟨236, true, (25253/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [17, 6, 26, 0, 33, 9, 8], ⟨16, true, (166809/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [16, 22, 24, 15, 10, 9, 30], ⟨17, true, (155817/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [17, 23, 25, 16, 4, 9, 27], ⟨127, true, (39767/250000)⟩⟩, ⟨.polynomial 26, [34, 2, 27], ⟨13, true, (352809/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (352809/1000000)⟩, ⟨127, true, (39767/250000)⟩, ⟨17, true, (155817/1000000)⟩, ⟨16, true, (166809/1000000)⟩, ⟨236, true, (25253/200000)⟩, ⟨679, true, (98323/1000000)⟩, ⟨123, true, (18117/50000)⟩, ⟨79, true, (16347/125000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 28, [34, 2, 26], ⟨15, true, (341817/1000000)⟩⟩, ⟨.polynomial 44, [5, 31, 11], ⟨235, true, (75167/200000)⟩⟩, ⟨.polynomial 42, [6, 10, 30], ⟨123, true, (181171/500000)⟩⟩, ⟨.polynomial 31, [20, 4, 29], ⟨125, true, (1793/5000)⟩⟩, ⟨.polynomial 45, [20, 29, 9], ⟨569, true, (290817/1000000)⟩⟩, ⟨.polynomial 43, [41, 29, 4, 32, 5, 30, 25], ⟨79, true, (130777/1000000)⟩⟩, ⟨.polynomial 46, [4, 30, 2, 33, 3, 31, 26], ⟨279, true, (116373/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [26, 32, 34, 25, 7, 6, 40], ⟨17, true, (155819/1000000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (155819/1000000)⟩, ⟨279, true, (116373/1000000)⟩, ⟨79, true, (130777/1000000)⟩, ⟨569, true, (290817/1000000)⟩, ⟨125, true, (1793/5000)⟩, ⟨123, true, (181171/500000)⟩, ⟨235, true, (75167/200000)⟩, ⟨15, true, (341817/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-290817/1000000),[])]
def factor1 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-155819/1000000),[])]
def factor2 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-116373/1000000),[])]
def factor3 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-130777/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨569, true, (290817/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((290817/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (155819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((155819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (116373/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((116373/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (130777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((130777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(220939/500000)), ((545223/1000000),(220/251)), ((441151/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((13217/62500),(161721/250000)), ((17669/31250),(220/251)), ((715409/1000000),1), ((31/251),(275273/500000)), ((31/251),(101063/200000)), ((702049/1000000),1)]

def cutGroup0 : List Cut := [⟨0,12,false,(101063/200000)⟩, ⟨1,8,true,(103467/500000)⟩, ⟨2,8,true,(105079/500000)⟩, ⟨3,8,true,(13217/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppmmpm.Stage1.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  exact coordinate_bounds p hbox hs hstate30


end Stage0

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmppmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
  exact Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmmpmp
