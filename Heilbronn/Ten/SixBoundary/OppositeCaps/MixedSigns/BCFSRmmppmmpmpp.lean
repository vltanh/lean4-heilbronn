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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppmmpmp

/-! The scalar contradiction of the BC/FS route Rmmppmmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpmpp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-30260134381/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-388008848769/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-187825943941/3921875000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 4 1 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-10260168151231/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 5 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10014491/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨156, false, (8150874617/12600200000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (117570467/251000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1317979783063/7843750000000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (57429471/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((57429471/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (137526979/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((137526979/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (117570467/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((117570467/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((1778931/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6665679427/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6665679427/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133429533/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133429533/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (1317979783063/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-1317979783063/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (113473021/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-113473021/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (6131949493/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 4 1 false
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
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (2101204857/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2101204857/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(-1,[15, 479]), (-1,[157, 49]), (1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 4 5 7 9
def clause : Clause := [[(-1,[457, 189]), (-1,[579, 148]), (-1,[479, 158]), (1,[459, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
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
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(1,[147, 259]), (-1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [[(1,[14, 578]), (-1,[148, 57]), (-1,[18, 457]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,6,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    signed_clause hs C63.terms (by
      have h := p.upper_area.1
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 56, 27], ⟨17, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [48, 46, 35], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 2, [65, 38, 63, 40, 19], ⟨356, true, (9419/62500)⟩⟩, ⟨.polynomial 3, [54, 42, 52, 44, 15], ⟨138, true, (103017/1000000)⟩⟩, ⟨.polynomial 4, [45, 36, 43, 39, 9], ⟨148, true, (2268/15625)⟩⟩, ⟨.polynomial 5, [68, 36, 59, 47, 8], ⟨45, true, (245069/1000000)⟩⟩, ⟨.polynomial 6, [69, 33, 62, 44, 21], ⟨357, true, (9419/62500)⟩⟩, ⟨.polynomial 7, [69, 32, 60, 45, 22], ⟨139, true, (114221/1000000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (114221/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨45, true, (245069/1000000)⟩, ⟨148, true, (2268/15625)⟩, ⟨138, true, (103017/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨245, true, (145901/500000)⟩, ⟨17, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 29, 52, 38, 14], ⟨149, true, (95717/1000000)⟩⟩, ⟨.polynomial 9, [50, 37, 45, 44, 13], ⟨146, true, (173507/1000000)⟩⟩, ⟨.polynomial 10, [51, 62, 0, 70, 46, 68, 23], ⟨346, true, (27931/250000)⟩⟩, ⟨.polynomial 11, [44, 55, 34, 59, 40, 57, 12], ⟨127, true, (187419/1000000)⟩⟩, ⟨.polynomial 12, [50, 76, 69, 62, 74, 57, 30], ⟨126, true, (11561/100000)⟩⟩, ⟨.polynomial 13, [79, 49, 58, 75, 77, 51, 23], ⟨56, true, (138693/1000000)⟩⟩, ⟨.polynomial 14, [8, 6, 45, 76, 68, 55, 18], ⟨49, true, (5293/20000)⟩⟩, ⟨.polynomial 15, [74, 11, 67, 56, 73, 51, 32], ⟨468, true, (58767/500000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (58767/500000)⟩, ⟨49, true, (5293/20000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨126, true, (11561/100000)⟩, ⟨127, true, (187419/1000000)⟩, ⟨346, true, (27931/250000)⟩, ⟨146, true, (173507/1000000)⟩, ⟨149, true, (95717/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 12, 68, 54, 71, 52, 33], ⟨568, true, (135869/1000000)⟩⟩, ⟨.polynomial 17, [15, 53, 62, 58, 64, 55, 27], ⟨456, true, (179729/1000000)⟩⟩, ⟨.polynomial 18, [56, 47, 43, 58, 10, 51, 21], ⟨147, true, (20103/200000)⟩⟩, ⟨.polynomial 19, [76, 48, 46, 4, 75, 10, 20], ⟨17, true, (129939/1000000)⟩⟩, ⟨.polynomial 20, [87, 47, 68, 76, 85, 53, 36], ⟨257, true, (26633/250000)⟩⟩, ⟨.polynomial 21, [54, 41, 44, 16, 50, 47, 22], ⟨178, true, (105101/1000000)⟩⟩, ⟨.polynomial 22, [64, 43, 60, 51, 63, 45, 24], ⟨379, true, (93963/500000)⟩⟩, ⟨.polynomial 23, [82, 75, 7], ⟨48, true, (151767/500000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (151767/500000)⟩, ⟨379, true, (93963/500000)⟩, ⟨178, true, (105101/1000000)⟩, ⟨257, true, (26633/250000)⟩, ⟨17, true, (129939/1000000)⟩, ⟨147, true, (20103/200000)⟩, ⟨456, true, (179729/1000000)⟩, ⟨568, true, (135869/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [80, 4, 51], ⟨15, true, (315939/1000000)⟩⟩, ⟨.polynomial 25, [11, 77, 8], ⟨58, true, (183781/500000)⟩⟩, ⟨.polynomial 26, [76, 71, 23], ⟨235, true, (5261/15625)⟩⟩, ⟨.polynomial 27, [74, 72, 9], ⟨245, true, (365729/1000000)⟩⟩, ⟨.polynomial 28, [7, 16, 55], ⟨125, true, (386951/1000000)⟩⟩, ⟨.polynomial 29, [74, 72, 12], ⟨258, true, (321869/1000000)⟩⟩, ⟨.polynomial 30, [23, 7, 53], ⟨359, true, (43163/100000)⟩⟩, ⟨.polynomial 31, [64, 12, 58], ⟨145, true, (57303/200000)⟩⟩]
def state3 : List Endpoint := [⟨145, true, (57303/200000)⟩, ⟨359, true, (43163/100000)⟩, ⟨258, true, (321869/1000000)⟩, ⟨125, true, (386951/1000000)⟩, ⟨245, true, (365729/1000000)⟩, ⟨235, true, (5261/15625)⟩, ⟨58, true, (183781/500000)⟩, ⟨15, true, (315939/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [59, 56, 10], ⟨158, true, (291101/1000000)⟩⟩, ⟨.polynomial 33, [8, 33], ⟨16, true, (116157/1000000)⟩⟩, ⟨.polynomial 34, [9], ⟨13, true, (315939/1000000)⟩⟩, ⟨.polynomial 35, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 36, [], ⟨458, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 26, 96, 98, 12, 75, 5], ⟨156, true, (12723/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 27, 97, 99, 94, 31, 71], ⟨567, true, (49747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 36, 25, 100, 92, 31, 64], ⟨169, true, (96357/1000000)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (96357/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (12723/40000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨13, true, (315939/1000000)⟩, ⟨16, true, (116157/1000000)⟩, ⟨158, true, (291101/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, true, (96357/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (12723/40000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨13, true, (315939/1000000)⟩, ⟨16, true, (116157/1000000)⟩, ⟨158, true, (291101/1000000)⟩, ⟨145, true, (57303/200000)⟩, ⟨359, true, (43163/100000)⟩, ⟨258, true, (321869/1000000)⟩, ⟨125, true, (386951/1000000)⟩, ⟨245, true, (365729/1000000)⟩, ⟨235, true, (5261/15625)⟩, ⟨58, true, (183781/500000)⟩, ⟨15, true, (315939/1000000)⟩, ⟨48, true, (151767/500000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨147, true, (20103/200000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨126, true, (11561/100000)⟩, ⟨146, true, (173507/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨148, true, (2268/15625)⟩, ⟨138, true, (103017/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 26, 27, 30, 33, 35, 36, 37, 39, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 67, 69, 71, 73, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 92, 93, 96, 99, 100, 101, 103, 104, 105, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [43, 54, 6, 71, 16, 57, 24], ⟨468, true, (26003/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [44, 55, 7, 72, 15, 56, 8], ⟨568, true, (159603/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [42, 0, 68, 22, 78, 15, 67], ⟨236, true, (59429/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [40, 29, 65, 0, 77, 8, 18], ⟨16, true, (6229/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [40, 58, 25, 1, 16, 63, 12], ⟨456, true, (93497/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [41, 59, 26, 2, 15, 60, 12], ⟨568, true, (80463/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [41, 1, 68, 69, 70, 17], ⟨126, true, (1848/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 29, 0, 70, 72, 64, 32], ⟨368, true, (47031/500000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (47031/500000)⟩, ⟨126, true, (1848/15625)⟩, ⟨568, true, (80463/500000)⟩, ⟨456, true, (93497/500000)⟩, ⟨16, true, (6229/40000)⟩, ⟨236, true, (59429/500000)⟩, ⟨568, true, (159603/1000000)⟩, ⟨468, true, (26003/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 56, 25, 31, 13, 23, 75], ⟨17, true, (88087/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [37, 57, 60, 62, 73, 20, 70], ⟨127, true, (3649/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [38, 58, 61, 63, 32, 12, 10], ⟨167, true, (19637/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [39, 59, 62, 64, 35, 18, 56], ⟨178, true, (143859/1000000)⟩⟩, ⟨.polynomial 37, [28, 51], ⟨148, true, (89981/500000)⟩⟩, ⟨.polynomial 38, [84, 9, 67], ⟨13, true, (13669/40000)⟩⟩, ⟨.polynomial 39, [83, 80, 13], ⟨48, true, (63203/200000)⟩⟩, ⟨.polynomial 0, [83, 6, 65], ⟨15, true, (181087/500000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (181087/500000)⟩, ⟨48, true, (63203/200000)⟩, ⟨13, true, (13669/40000)⟩, ⟨148, true, (89981/500000)⟩, ⟨178, true, (143859/1000000)⟩, ⟨167, true, (19637/125000)⟩, ⟨127, true, (3649/15625)⟩, ⟨17, true, (88087/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 40, [36, 82, 10], ⟨58, true, (392619/1000000)⟩⟩, ⟨.polynomial 41, [13, 83, 64], ⟨18, true, (13669/40000)⟩⟩, ⟨.polynomial 42, [15, 11, 72], ⟨123, true, (33013/100000)⟩⟩, ⟨.polynomial 1, [82, 81, 14], ⟨245, true, (186497/500000)⟩⟩, ⟨.polynomial 43, [38, 10, 70], ⟨125, true, (108267/250000)⟩⟩, ⟨.polynomial 44, [83, 81, 15], ⟨258, true, (173463/500000)⟩⟩, ⟨.polynomial 45, [72, 23, 11], ⟨156, true, (34959/100000)⟩⟩, ⟨.polynomial 3, [4, 80, 88, 81, 61], ⟨138, true, (55111/500000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (55111/500000)⟩, ⟨156, true, (34959/100000)⟩, ⟨258, true, (173463/500000)⟩, ⟨125, true, (108267/250000)⟩, ⟨245, true, (186497/500000)⟩, ⟨123, true, (33013/100000)⟩, ⟨18, true, (13669/40000)⟩, ⟨58, true, (392619/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [10, 32, 8, 82, 55], ⟨14, true, (29851/100000)⟩⟩, ⟨.polynomial 7, [11, 74, 92, 81, 66], ⟨139, true, (6153/50000)⟩⟩, ⟨.polynomial 47, [8, 72, 93, 14, 53], ⟨189, true, (47637/500000)⟩⟩, ⟨.polynomial 8, [91, 73, 88, 46, 59], ⟨149, true, (96949/1000000)⟩⟩, ⟨.polynomial 9, [86, 5, 82, 36, 59], ⟨146, true, (105357/500000)⟩⟩, ⟨.polynomial 48, [85, 95, 6, 99, 83, 12, 68], ⟨356, true, (39331/250000)⟩⟩, ⟨.polynomial 49, [84, 8, 22, 9, 6, 92, 67], ⟨168, true, (110559/1000000)⟩⟩, ⟨.polynomial 50, [77, 11, 82, 10, 3, 49, 64], ⟨147, true, (113271/1000000)⟩⟩]
def state8 : List Endpoint := [⟨147, true, (113271/1000000)⟩, ⟨168, true, (110559/1000000)⟩, ⟨356, true, (39331/250000)⟩, ⟨146, true, (105357/500000)⟩, ⟨149, true, (96949/1000000)⟩, ⟨189, true, (47637/500000)⟩, ⟨139, true, (6153/50000)⟩, ⟨14, true, (29851/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨147, true, (113271/1000000)⟩, ⟨168, true, (110559/1000000)⟩, ⟨356, true, (39331/250000)⟩, ⟨146, true, (105357/500000)⟩, ⟨189, true, (47637/500000)⟩, ⟨139, true, (6153/50000)⟩, ⟨14, true, (29851/100000)⟩, ⟨138, true, (55111/500000)⟩, ⟨156, true, (34959/100000)⟩, ⟨258, true, (173463/500000)⟩, ⟨125, true, (108267/250000)⟩, ⟨245, true, (186497/500000)⟩, ⟨18, true, (13669/40000)⟩, ⟨15, true, (181087/500000)⟩, ⟨48, true, (63203/200000)⟩, ⟨13, true, (13669/40000)⟩, ⟨148, true, (89981/500000)⟩, ⟨178, true, (143859/1000000)⟩, ⟨17, true, (88087/500000)⟩, ⟨568, true, (80463/500000)⟩, ⟨16, true, (6229/40000)⟩, ⟨236, true, (59429/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 23, 26, 28, 29, 33, 35, 36, 41, 49, 50, 55, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [54, 71, 13, 21, 15, 60, 44], ⟨126, true, (5671/40000)⟩⟩, ⟨.polynomial 17, [12, 53, 61, 57, 62, 55, 38], ⟨456, true, (19117/100000)⟩⟩, ⟨.polynomial 51, [75, 10, 8, 62, 74, 0, 38], ⟨56, true, (40809/250000)⟩⟩, ⟨.polynomial 52, [19, 69, 15, 54, 17, 51, 45], ⟨578, true, (51731/500000)⟩⟩, ⟨.polynomial 25, [1, 68, 23], ⟨58, true, (208581/500000)⟩⟩, ⟨.polynomial 53, [26, 4, 57], ⟨123, true, (353633/1000000)⟩⟩, ⟨.polynomial 27, [67, 66, 4], ⟨245, true, (37717/100000)⟩⟩, ⟨.polynomial 31, [58, 7, 55], ⟨145, true, (299271/1000000)⟩⟩]
def state9 : List Endpoint := [⟨145, true, (299271/1000000)⟩, ⟨245, true, (37717/100000)⟩, ⟨123, true, (353633/1000000)⟩, ⟨58, true, (208581/500000)⟩, ⟨578, true, (51731/500000)⟩, ⟨56, true, (40809/250000)⟩, ⟨456, true, (19117/100000)⟩, ⟨126, true, (5671/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 32, [56, 4, 25], ⟨158, true, (340321/1000000)⟩⟩, ⟨.polynomial 34, [22], ⟨13, true, (181087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 12, 7, 79, 75, 15, 57], ⟨169, true, (49299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [54, 63, 31, 80, 25, 66, 27], ⟨468, true, (136679/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [53, 60, 30, 78, 7, 3], ⟨578, true, (106737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [53, 14, 77, 33, 87, 7, 76], ⟨236, true, (12519/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 16, 74, 0, 86, 4, 27], ⟨16, true, (170997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [52, 67, 14, 1, 8, 72, 7], ⟨456, true, (19259/100000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (19259/100000)⟩, ⟨16, true, (170997/1000000)⟩, ⟨236, true, (12519/100000)⟩, ⟨578, true, (106737/1000000)⟩, ⟨468, true, (136679/1000000)⟩, ⟨169, true, (49299/500000)⟩, ⟨13, true, (181087/500000)⟩, ⟨158, true, (340321/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [53, 68, 15, 2, 25, 69, 7], ⟨568, true, (87847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 20, 16, 78, 80, 72, 24], ⟨368, true, (94827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 64, 44, 46, 8, 31, 83], ⟨17, true, (193423/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [49, 65, 68, 70, 81, 29, 78], ⟨127, true, (60727/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [50, 66, 69, 71, 23, 28, 9], ⟨167, true, (172393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [51, 67, 70, 72, 37, 12, 25], ⟨178, true, (81143/500000)⟩⟩, ⟨.polynomial 37, [36, 62], ⟨148, true, (93681/500000)⟩⟩, ⟨.polynomial 39, [90, 87, 11], ⟨48, true, (322679/1000000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (322679/1000000)⟩, ⟨148, true, (93681/500000)⟩, ⟨178, true, (81143/500000)⟩, ⟨167, true, (172393/1000000)⟩, ⟨127, true, (60727/250000)⟩, ⟨17, true, (193423/1000000)⟩, ⟨368, true, (94827/1000000)⟩, ⟨568, true, (87847/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [90, 5, 72], ⟨15, true, (379423/1000000)⟩⟩, ⟨.polynomial 40, [22, 89, 8], ⟨58, true, (43193/100000)⟩⟩, ⟨.polynomial 41, [11, 90, 27], ⟨18, true, (93639/250000)⟩⟩, ⟨.polynomial 42, [13, 26, 79], ⟨123, true, (71993/200000)⟩⟩, ⟨.polynomial 1, [89, 88, 12], ⟨245, true, (37859/100000)⟩⟩, ⟨.polynomial 43, [56, 9, 77], ⟨125, true, (11061/25000)⟩⟩, ⟨.polynomial 44, [90, 88, 13], ⟨258, true, (180847/500000)⟩⟩, ⟨.polynomial 45, [79, 53, 10], ⟨156, true, (364887/1000000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (364887/1000000)⟩, ⟨258, true, (180847/500000)⟩, ⟨125, true, (11061/25000)⟩, ⟨245, true, (37859/100000)⟩, ⟨123, true, (71993/200000)⟩, ⟨18, true, (93639/250000)⟩, ⟨58, true, (43193/100000)⟩, ⟨15, true, (379423/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨156, true, (364887/1000000)⟩, ⟨258, true, (180847/500000)⟩, ⟨125, true, (11061/25000)⟩, ⟨245, true, (37859/100000)⟩, ⟨123, true, (71993/200000)⟩, ⟨18, true, (93639/250000)⟩, ⟨58, true, (43193/100000)⟩, ⟨15, true, (379423/1000000)⟩, ⟨48, true, (322679/1000000)⟩, ⟨148, true, (93681/500000)⟩, ⟨178, true, (81143/500000)⟩, ⟨17, true, (193423/1000000)⟩, ⟨368, true, (94827/1000000)⟩, ⟨568, true, (87847/500000)⟩, ⟨456, true, (19259/100000)⟩, ⟨16, true, (170997/1000000)⟩, ⟨236, true, (12519/100000)⟩, ⟨578, true, (106737/1000000)⟩, ⟨13, true, (181087/500000)⟩, ⟨145, true, (299271/1000000)⟩, ⟨147, true, (113271/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 22, 24, 32, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 54, [46, 17, 10], ⟨158, true, (362023/1000000)⟩⟩, ⟨.polynomial 3, [5, 54, 61, 55, 39], ⟨138, true, (57213/500000)⟩⟩, ⟨.polynomial 55, [65, 1, 8, 48, 42], ⟨578, true, (27969/250000)⟩⟩, ⟨.polynomial 46, [21, 22, 10, 57, 35], ⟨14, true, (159681/500000)⟩⟩, ⟨.polynomial 7, [22, 49, 66, 56, 44], ⟨139, true, (125941/1000000)⟩⟩, ⟨.polynomial 47, [10, 48, 67, 15, 33], ⟨189, true, (105331/1000000)⟩⟩, ⟨.polynomial 8, [65, 49, 62, 26, 39], ⟨149, true, (49521/500000)⟩⟩, ⟨.polynomial 9, [61, 7, 57, 26, 39], ⟨146, true, (219957/1000000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (219957/1000000)⟩, ⟨149, true, (49521/500000)⟩, ⟨189, true, (105331/1000000)⟩, ⟨139, true, (125941/1000000)⟩, ⟨14, true, (159681/500000)⟩, ⟨578, true, (27969/250000)⟩, ⟨138, true, (57213/500000)⟩, ⟨158, true, (362023/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 48, [60, 69, 8, 73, 58, 14, 47], ⟨356, true, (164069/1000000)⟩⟩, ⟨.polynomial 49, [59, 10, 21, 11, 7, 66, 46], ⟨168, true, (57261/500000)⟩⟩, ⟨.polynomial 50, [53, 13, 57, 12, 3, 36, 44], ⟨147, true, (14427/125000)⟩⟩, ⟨.polynomial 12, [63, 79, 18, 27, 29, 68, 53], ⟨126, true, (5961/40000)⟩⟩, ⟨.polynomial 51, [82, 12, 8, 69, 81, 26, 47], ⟨56, true, (42617/250000)⟩⟩, ⟨.polynomial 25, [0, 74, 26], ⟨58, true, (219581/500000)⟩⟩, ⟨.polynomial 53, [30, 2, 64], ⟨123, true, (73443/200000)⟩⟩, ⟨.polynomial 31, [64, 4, 61], ⟨145, true, (37677/125000)⟩⟩]
def state14 : List Endpoint := [⟨145, true, (37677/125000)⟩, ⟨123, true, (73443/200000)⟩, ⟨58, true, (219581/500000)⟩, ⟨56, true, (42617/250000)⟩, ⟨126, true, (5961/40000)⟩, ⟨147, true, (14427/125000)⟩, ⟨168, true, (57261/500000)⟩, ⟨356, true, (164069/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [62, 13, 26], ⟨158, true, (183581/500000)⟩⟩, ⟨.polynomial 56, [33, 40], ⟨268, true, (47359/500000)⟩⟩, ⟨.polynomial 34, [25], ⟨13, true, (379423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 10, 6, 85, 81, 14, 64], ⟨169, true, (49703/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [61, 70, 35, 86, 28, 73, 29], ⟨468, true, (138661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [61, 67, 32, 84, 7, 4], ⟨578, true, (5681/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 12, 83, 37, 93, 7, 82], ⟨236, true, (126867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [60, 14, 80, 0, 92, 4, 30], ⟨16, true, (176633/1000000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (176633/1000000)⟩, ⟨236, true, (126867/1000000)⟩, ⟨578, true, (5681/50000)⟩, ⟨468, true, (138661/1000000)⟩, ⟨169, true, (49703/500000)⟩, ⟨13, true, (379423/1000000)⟩, ⟨268, true, (47359/500000)⟩, ⟨158, true, (183581/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [60, 74, 12, 1, 27, 79, 8], ⟨456, true, (193649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [61, 75, 13, 2, 26, 76, 8], ⟨568, true, (183563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 18, 14, 84, 86, 79, 24], ⟨368, true, (95273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [58, 71, 52, 54, 8, 34, 89], ⟨17, true, (199859/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [57, 72, 75, 77, 87, 30, 84], ⟨127, true, (244813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [58, 73, 76, 78, 21, 29, 9], ⟨167, true, (8893/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [59, 74, 77, 79, 39, 13, 24], ⟨178, true, (87607/500000)⟩⟩, ⟨.polynomial 37, [39, 70], ⟨148, true, (191313/1000000)⟩⟩]
def state16 : List Endpoint := [⟨148, true, (191313/1000000)⟩, ⟨178, true, (87607/500000)⟩, ⟨167, true, (8893/50000)⟩, ⟨127, true, (244813/1000000)⟩, ⟨17, true, (199859/1000000)⟩, ⟨368, true, (95273/1000000)⟩, ⟨568, true, (183563/1000000)⟩, ⟨456, true, (193649/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨148, true, (191313/1000000)⟩, ⟨178, true, (87607/500000)⟩, ⟨167, true, (8893/50000)⟩, ⟨127, true, (244813/1000000)⟩, ⟨17, true, (199859/1000000)⟩, ⟨368, true, (95273/1000000)⟩, ⟨568, true, (183563/1000000)⟩, ⟨456, true, (193649/1000000)⟩, ⟨16, true, (176633/1000000)⟩, ⟨236, true, (126867/1000000)⟩, ⟨578, true, (5681/50000)⟩, ⟨468, true, (138661/1000000)⟩, ⟨13, true, (379423/1000000)⟩, ⟨268, true, (47359/500000)⟩, ⟨145, true, (37677/125000)⟩, ⟨56, true, (42617/250000)⟩, ⟨126, true, (5961/40000)⟩, ⟨147, true, (14427/125000)⟩, ⟨168, true, (57261/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 19, 20, 21, 22, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [62, 59, 11], ⟨48, true, (324661/1000000)⟩⟩, ⟨.polynomial 0, [62, 5, 45], ⟨15, true, (385859/1000000)⟩⟩, ⟨.polynomial 40, [17, 61, 8], ⟨58, true, (447031/1000000)⟩⟩, ⟨.polynomial 41, [11, 62, 21], ⟨18, true, (76831/200000)⟩⟩, ⟨.polynomial 42, [13, 20, 52], ⟨123, true, (92223/250000)⟩⟩, ⟨.polynomial 1, [61, 60, 12], ⟨245, true, (379649/1000000)⟩⟩, ⟨.polynomial 43, [30, 9, 50], ⟨125, true, (88869/200000)⟩⟩, ⟨.polynomial 44, [62, 20, 13], ⟨258, true, (371281/1000000)⟩⟩]
def state17 : List Endpoint := [⟨258, true, (371281/1000000)⟩, ⟨125, true, (88869/200000)⟩, ⟨245, true, (379649/1000000)⟩, ⟨123, true, (92223/250000)⟩, ⟨18, true, (76831/200000)⟩, ⟨58, true, (447031/1000000)⟩, ⟨15, true, (385859/1000000)⟩, ⟨48, true, (324661/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [52, 27, 10], ⟨156, true, (185177/500000)⟩⟩, ⟨.polynomial 54, [53, 19, 10], ⟨158, true, (190917/500000)⟩⟩, ⟨.polynomial 3, [5, 61, 68, 62, 46], ⟨138, true, (28921/250000)⟩⟩, ⟨.polynomial 55, [72, 1, 8, 55, 49], ⟨578, true, (29199/250000)⟩⟩, ⟨.polynomial 46, [24, 26, 10, 64, 42], ⟨14, true, (329499/1000000)⟩⟩, ⟨.polynomial 7, [25, 56, 73, 63, 51], ⟨139, true, (32093/250000)⟩⟩, ⟨.polynomial 47, [10, 55, 74, 15, 40], ⟨189, true, (109751/1000000)⟩⟩, ⟨.polynomial 8, [72, 56, 69, 32, 46], ⟨149, true, (99393/1000000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (99393/1000000)⟩, ⟨189, true, (109751/1000000)⟩, ⟨139, true, (32093/250000)⟩, ⟨14, true, (329499/1000000)⟩, ⟨578, true, (29199/250000)⟩, ⟨138, true, (28921/250000)⟩, ⟨158, true, (190917/500000)⟩, ⟨156, true, (185177/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [68, 7, 64, 30, 46], ⟨146, true, (44601/200000)⟩⟩, ⟨.polynomial 48, [67, 76, 8, 80, 65, 14, 54], ⟨356, true, (166609/1000000)⟩⟩, ⟨.polynomial 49, [66, 10, 23, 11, 7, 73, 53], ⟨168, true, (23273/200000)⟩⟩, ⟨.polynomial 50, [60, 13, 64, 12, 3, 43, 51], ⟨147, true, (115831/1000000)⟩⟩, ⟨.polynomial 12, [70, 86, 18, 29, 32, 75, 60], ⟨126, true, (152513/1000000)⟩⟩, ⟨.polynomial 51, [89, 12, 8, 76, 88, 28, 54], ⟨56, true, (173397/1000000)⟩⟩, ⟨.polynomial 25, [0, 81, 28], ⟨58, true, (11249/25000)⟩⟩, ⟨.polynomial 53, [32, 2, 71], ⟨123, true, (18619/50000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (18619/50000)⟩, ⟨58, true, (11249/25000)⟩, ⟨56, true, (173397/1000000)⟩, ⟨126, true, (152513/1000000)⟩, ⟨147, true, (115831/1000000)⟩, ⟨168, true, (23273/200000)⟩, ⟨356, true, (166609/1000000)⟩, ⟨146, true, (44601/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [71, 4, 68], ⟨145, true, (301831/1000000)⟩⟩, ⟨.polynomial 32, [69, 13, 26], ⟨158, true, (38501/100000)⟩⟩, ⟨.polynomial 56, [35, 47], ⟨268, true, (95987/1000000)⟩⟩, ⟨.polynomial 34, [25], ⟨13, true, (385859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 10, 6, 92, 88, 14, 71], ⟨169, true, (99997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 77, 37, 93, 28, 80, 29], ⟨468, true, (139497/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [68, 74, 34, 91, 7, 4], ⟨578, true, (14707/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 12, 90, 39, 100, 7, 89], ⟨236, true, (25501/200000)⟩⟩]
def state20 : List Endpoint := [⟨236, true, (25501/200000)⟩, ⟨578, true, (14707/125000)⟩, ⟨468, true, (139497/1000000)⟩, ⟨169, true, (99997/1000000)⟩, ⟨13, true, (385859/1000000)⟩, ⟨268, true, (95987/1000000)⟩, ⟨158, true, (38501/100000)⟩, ⟨145, true, (301831/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [67, 14, 87, 0, 99, 4, 30], ⟨16, true, (4469/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [67, 81, 12, 1, 27, 86, 8], ⟨456, true, (3881/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 82, 13, 2, 26, 83, 8], ⟨568, true, (188627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 18, 14, 91, 93, 86, 24], ⟨368, true, (47703/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [65, 78, 59, 61, 8, 34, 96], ⟨17, true, (10113/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [64, 79, 82, 84, 94, 30, 91], ⟨127, true, (613/2500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [65, 80, 83, 85, 90, 88, 24], ⟨137, true, (276107/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [66, 81, 84, 86, 22, 30, 10], ⟨167, true, (179941/1000000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (179941/1000000)⟩, ⟨137, true, (276107/1000000)⟩, ⟨127, true, (613/2500)⟩, ⟨17, true, (10113/50000)⟩, ⟨368, true, (47703/500000)⟩, ⟨568, true, (188627/1000000)⟩, ⟨456, true, (3881/20000)⟩, ⟨16, true, (4469/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨167, true, (179941/1000000)⟩, ⟨137, true, (276107/1000000)⟩, ⟨127, true, (613/2500)⟩, ⟨17, true, (10113/50000)⟩, ⟨368, true, (47703/500000)⟩, ⟨568, true, (188627/1000000)⟩, ⟨456, true, (3881/20000)⟩, ⟨16, true, (4469/25000)⟩, ⟨236, true, (25501/200000)⟩, ⟨578, true, (14707/125000)⟩, ⟨468, true, (139497/1000000)⟩, ⟨13, true, (385859/1000000)⟩, ⟨268, true, (95987/1000000)⟩, ⟨158, true, (38501/100000)⟩, ⟨145, true, (301831/1000000)⟩, ⟨56, true, (173397/1000000)⟩, ⟨126, true, (152513/1000000)⟩, ⟨147, true, (115831/1000000)⟩, ⟨168, true, (23273/200000)⟩, ⟨189, true, (109751/1000000)⟩, ⟨48, true, (324661/1000000)⟩, ⟨148, true, (191313/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 25, 39, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [30, 45, 48, 50, 21, 13, 19], ⟨178, true, (45567/250000)⟩⟩, ⟨.polynomial 37, [21, 41], ⟨148, true, (24061/125000)⟩⟩, ⟨.polynomial 39, [67, 64, 12], ⟨48, true, (325497/1000000)⟩⟩, ⟨.polynomial 0, [67, 6, 50], ⟨15, true, (19413/50000)⟩⟩, ⟨.polynomial 40, [19, 66, 9], ⟨58, true, (28439/62500)⟩⟩, ⟨.polynomial 41, [12, 67, 23], ⟨18, true, (621/1600)⟩⟩, ⟨.polynomial 42, [14, 22, 57], ⟨123, true, (186509/500000)⟩⟩, ⟨.polynomial 1, [66, 65, 13], ⟨245, true, (7601/20000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (7601/20000)⟩, ⟨123, true, (186509/500000)⟩, ⟨18, true, (621/1600)⟩, ⟨58, true, (28439/62500)⟩, ⟨15, true, (19413/50000)⟩, ⟨48, true, (325497/1000000)⟩, ⟨148, true, (24061/125000)⟩, ⟨178, true, (45567/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [35, 10, 55], ⟨125, true, (111183/250000)⟩⟩, ⟨.polynomial 44, [67, 21, 14], ⟨258, true, (188807/500000)⟩⟩, ⟨.polynomial 45, [57, 32, 10], ⟨156, true, (74487/200000)⟩⟩, ⟨.polynomial 54, [58, 20, 10], ⟨158, true, (98231/250000)⟩⟩, ⟨.polynomial 3, [5, 66, 73, 67, 51], ⟨138, true, (58133/500000)⟩⟩, ⟨.polynomial 55, [77, 1, 8, 60, 54], ⟨578, true, (23897/200000)⟩⟩, ⟨.polynomial 46, [25, 28, 10, 69, 47], ⟨14, true, (166567/500000)⟩⟩, ⟨.polynomial 57, [26, 59, 78, 16, 44], ⟨139, true, (64941/500000)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (64941/500000)⟩, ⟨14, true, (166567/500000)⟩, ⟨578, true, (23897/200000)⟩, ⟨138, true, (58133/500000)⟩, ⟨158, true, (98231/250000)⟩, ⟨156, true, (74487/200000)⟩, ⟨258, true, (188807/500000)⟩, ⟨125, true, (111183/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [10, 60, 79, 15, 45], ⟨189, true, (55957/500000)⟩⟩, ⟨.polynomial 8, [77, 61, 74, 34, 51], ⟨149, true, (49731/500000)⟩⟩, ⟨.polynomial 9, [73, 7, 69, 32, 51], ⟨146, true, (112061/500000)⟩⟩, ⟨.polynomial 48, [72, 81, 8, 85, 70, 14, 59], ⟨356, true, (167853/1000000)⟩⟩, ⟨.polynomial 49, [71, 10, 24, 11, 7, 78, 58], ⟨168, true, (117347/1000000)⟩⟩, ⟨.polynomial 50, [65, 13, 69, 12, 3, 48, 56], ⟨147, true, (57969/500000)⟩⟩, ⟨.polynomial 12, [75, 91, 18, 30, 33, 80, 65], ⟨126, true, (76913/500000)⟩⟩, ⟨.polynomial 51, [94, 12, 8, 81, 93, 29, 59], ⟨56, true, (174487/1000000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (174487/1000000)⟩, ⟨126, true, (76913/500000)⟩, ⟨147, true, (57969/500000)⟩, ⟨168, true, (117347/1000000)⟩, ⟨356, true, (167853/1000000)⟩, ⟨146, true, (112061/500000)⟩, ⟨149, true, (49731/500000)⟩, ⟨189, true, (55957/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 25, [0, 86, 29], ⟨58, true, (228057/500000)⟩⟩, ⟨.polynomial 53, [33, 2, 76], ⟨123, true, (374331/1000000)⟩⟩, ⟨.polynomial 31, [76, 4, 73], ⟨145, true, (150969/500000)⟩⟩, ⟨.polynomial 32, [74, 13, 26], ⟨158, true, (394753/1000000)⟩⟩, ⟨.polynomial 56, [36, 52], ⟨268, true, (9647/100000)⟩⟩, ⟨.polynomial 34, [25], ⟨13, true, (19413/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 10, 6, 97, 93, 14, 76], ⟨169, true, (50171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [73, 82, 38, 98, 28, 85, 29], ⟨468, true, (6989/50000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (6989/50000)⟩, ⟨169, true, (50171/500000)⟩, ⟨13, true, (19413/50000)⟩, ⟨268, true, (9647/100000)⟩, ⟨158, true, (394753/1000000)⟩, ⟨145, true, (150969/500000)⟩, ⟨123, true, (374331/1000000)⟩, ⟨58, true, (228057/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [73, 79, 35, 96, 7, 4], ⟨578, true, (14987/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [73, 12, 95, 40, 105, 7, 94], ⟨236, true, (63873/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [72, 14, 92, 0, 104, 4, 30], ⟨16, true, (89779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 86, 12, 1, 27, 91, 8], ⟨456, true, (12137/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [73, 87, 13, 2, 26, 88, 8], ⟨568, true, (191511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 18, 14, 96, 98, 91, 24], ⟨368, true, (23867/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [70, 83, 64, 66, 8, 34, 101], ⟨17, true, (50789/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [69, 84, 87, 89, 99, 30, 96], ⟨127, true, (245279/1000000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (245279/1000000)⟩, ⟨17, true, (50789/250000)⟩, ⟨368, true, (23867/250000)⟩, ⟨568, true, (191511/1000000)⟩, ⟨456, true, (12137/62500)⟩, ⟨16, true, (89779/500000)⟩, ⟨236, true, (63873/500000)⟩, ⟨578, true, (14987/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨127, true, (245279/1000000)⟩, ⟨17, true, (50789/250000)⟩, ⟨368, true, (23867/250000)⟩, ⟨568, true, (191511/1000000)⟩, ⟨456, true, (12137/62500)⟩, ⟨16, true, (89779/500000)⟩, ⟨236, true, (63873/500000)⟩, ⟨578, true, (14987/125000)⟩, ⟨468, true, (6989/50000)⟩, ⟨169, true, (50171/500000)⟩, ⟨13, true, (19413/50000)⟩, ⟨268, true, (9647/100000)⟩, ⟨158, true, (394753/1000000)⟩, ⟨145, true, (150969/500000)⟩, ⟨56, true, (174487/1000000)⟩, ⟨126, true, (76913/500000)⟩, ⟨147, true, (57969/500000)⟩, ⟨168, true, (117347/1000000)⟩, ⟨146, true, (112061/500000)⟩, ⟨189, true, (55957/500000)⟩, ⟨139, true, (64941/500000)⟩, ⟨156, true, (74487/200000)⟩, ⟨48, true, (325497/1000000)⟩, ⟨148, true, (24061/125000)⟩, ⟨567, true, (49747/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 23, 24, 29, 37, 38, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [32, 47, 50, 52, 57, 55, 20], ⟨137, true, (277003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [33, 48, 51, 53, 19, 22, 10], ⟨167, true, (45199/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [34, 49, 52, 54, 25, 14, 21], ⟨178, true, (185771/1000000)⟩⟩, ⟨.polynomial 37, [25, 45], ⟨148, true, (24123/125000)⟩⟩, ⟨.polynomial 39, [71, 68, 12], ⟨48, true, (16289/50000)⟩⟩, ⟨.polynomial 0, [71, 6, 54], ⟨15, true, (97289/250000)⟩⟩, ⟨.polynomial 40, [20, 70, 9], ⟨58, true, (229499/500000)⟩⟩, ⟨.polynomial 41, [12, 71, 24], ⟨18, true, (77981/200000)⟩⟩]
def state27 : List Endpoint := [⟨18, true, (77981/200000)⟩, ⟨58, true, (229499/500000)⟩, ⟨15, true, (97289/250000)⟩, ⟨48, true, (16289/50000)⟩, ⟨148, true, (24123/125000)⟩, ⟨178, true, (185771/1000000)⟩, ⟨167, true, (45199/250000)⟩, ⟨137, true, (277003/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 42, [14, 23, 61], ⟨123, true, (93643/250000)⟩⟩, ⟨.polynomial 1, [70, 69, 13], ⟨245, true, (11881/31250)⟩⟩, ⟨.polynomial 43, [39, 10, 59], ⟨125, true, (444811/1000000)⟩⟩, ⟨.polynomial 44, [71, 22, 14], ⟨258, true, (380981/1000000)⟩⟩, ⟨.polynomial 45, [61, 36, 10], ⟨156, true, (37329/100000)⟩⟩, ⟨.polynomial 54, [62, 20, 10], ⟨158, true, (398667/1000000)⟩⟩, ⟨.polynomial 3, [5, 70, 77, 71, 55], ⟨138, true, (23297/200000)⟩⟩, ⟨.polynomial 55, [81, 1, 8, 64, 58], ⟨578, true, (60427/500000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (60427/500000)⟩, ⟨138, true, (23297/200000)⟩, ⟨158, true, (398667/1000000)⟩, ⟨156, true, (37329/100000)⟩, ⟨258, true, (380981/1000000)⟩, ⟨125, true, (444811/1000000)⟩, ⟨245, true, (11881/31250)⟩, ⟨123, true, (93643/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 46, [26, 29, 10, 73, 51], ⟨14, true, (33447/100000)⟩⟩, ⟨.polynomial 57, [27, 63, 82, 16, 48], ⟨139, true, (130529/1000000)⟩⟩, ⟨.polynomial 47, [10, 64, 83, 15, 49], ⟨189, true, (112951/1000000)⟩⟩, ⟨.polynomial 8, [81, 65, 78, 35, 55], ⟨149, true, (99479/1000000)⟩⟩, ⟨.polynomial 9, [77, 7, 73, 33, 55], ⟨146, true, (112287/500000)⟩⟩, ⟨.polynomial 48, [76, 85, 8, 89, 74, 14, 63], ⟨356, true, (168449/1000000)⟩⟩, ⟨.polynomial 49, [75, 10, 24, 11, 7, 82, 62], ⟨168, true, (29459/250000)⟩⟩, ⟨.polynomial 50, [69, 13, 73, 12, 3, 52, 60], ⟨147, true, (1812/15625)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (1812/15625)⟩, ⟨168, true, (29459/250000)⟩, ⟨356, true, (168449/1000000)⟩, ⟨146, true, (112287/500000)⟩, ⟨149, true, (99479/1000000)⟩, ⟨189, true, (112951/1000000)⟩, ⟨139, true, (130529/1000000)⟩, ⟨14, true, (33447/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [79, 95, 18, 30, 34, 84, 69], ⟨126, true, (77159/500000)⟩⟩, ⟨.polynomial 51, [98, 12, 8, 85, 97, 29, 63], ⟨56, true, (43729/250000)⟩⟩, ⟨.polynomial 25, [0, 90, 29], ⟨58, true, (459427/1000000)⟩⟩, ⟨.polynomial 53, [33, 2, 80], ⟨123, true, (46883/125000)⟩⟩, ⟨.polynomial 31, [80, 4, 77], ⟨145, true, (18873/62500)⟩⟩, ⟨.polynomial 32, [78, 13, 26], ⟨158, true, (3197/8000)⟩⟩, ⟨.polynomial 56, [36, 56], ⟨268, true, (24163/250000)⟩⟩, ⟨.polynomial 34, [25], ⟨13, true, (97289/250000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (97289/250000)⟩, ⟨268, true, (24163/250000)⟩, ⟨158, true, (3197/8000)⟩, ⟨145, true, (18873/62500)⟩, ⟨123, true, (46883/125000)⟩, ⟨58, true, (459427/1000000)⟩, ⟨56, true, (43729/250000)⟩, ⟨126, true, (77159/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨13, true, (97289/250000)⟩, ⟨268, true, (24163/250000)⟩, ⟨158, true, (3197/8000)⟩, ⟨145, true, (18873/62500)⟩, ⟨123, true, (46883/125000)⟩, ⟨58, true, (459427/1000000)⟩, ⟨56, true, (43729/250000)⟩, ⟨126, true, (77159/500000)⟩, ⟨147, true, (1812/15625)⟩, ⟨168, true, (29459/250000)⟩, ⟨356, true, (168449/1000000)⟩, ⟨146, true, (112287/500000)⟩, ⟨189, true, (112951/1000000)⟩, ⟨139, true, (130529/1000000)⟩, ⟨138, true, (23297/200000)⟩, ⟨156, true, (37329/100000)⟩, ⟨258, true, (380981/1000000)⟩, ⟨125, true, (444811/1000000)⟩, ⟨245, true, (11881/31250)⟩, ⟨15, true, (97289/250000)⟩, ⟨48, true, (16289/50000)⟩, ⟨148, true, (24123/125000)⟩, ⟨17, true, (50789/250000)⟩, ⟨16, true, (89779/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 19, 20, 21, 22, 26, 27, 28, 33, 37, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [44, 10, 6, 68, 64, 13, 47], ⟨169, true, (100489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [44, 53, 24, 69, 21, 56, 22], ⟨468, true, (13989/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [44, 50, 24, 67, 2, 37], ⟨137, false, (287321/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [45, 51, 25, 68, 8, 5], ⟨578, true, (2421/20000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [45, 13, 67, 27, 77, 8, 66], ⟨236, true, (127837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [44, 15, 64, 0, 76, 5, 24], ⟨16, true, (11241/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [44, 58, 13, 1, 24, 63, 9], ⟨456, true, (194243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 59, 14, 2, 23, 60, 9], ⟨568, true, (192971/1000000)⟩⟩]
def state31 : List Endpoint := [⟨568, true, (192971/1000000)⟩, ⟨456, true, (194243/1000000)⟩, ⟨16, true, (11241/62500)⟩, ⟨236, true, (127837/1000000)⟩, ⟨578, true, (2421/20000)⟩, ⟨137, false, (287321/500000)⟩, ⟨468, true, (13989/100000)⟩, ⟨169, true, (100489/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 19, 15, 68, 70, 63, 22], ⟨368, true, (95491/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 55, 37, 39, 9, 28, 73], ⟨17, true, (20349/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [42, 56, 59, 61, 71, 27, 68], ⟨127, true, (49059/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [43, 57, 60, 62, 67, 65, 24], ⟨137, true, (277387/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [44, 58, 61, 63, 23, 27, 11], ⟨167, true, (45287/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [45, 59, 62, 64, 34, 15, 25], ⟨178, true, (187477/1000000)⟩⟩, ⟨.polynomial 37, [34, 55], ⟨148, true, (3018/15625)⟩⟩, ⟨.polynomial 39, [81, 78, 13], ⟨48, true, (32589/100000)⟩⟩]
def state32 : List Endpoint := [⟨48, true, (32589/100000)⟩, ⟨148, true, (3018/15625)⟩, ⟨178, true, (187477/1000000)⟩, ⟨167, true, (45287/250000)⟩, ⟨137, true, (277387/1000000)⟩, ⟨127, true, (49059/200000)⟩, ⟨17, true, (20349/100000)⟩, ⟨368, true, (95491/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 0, [81, 6, 64], ⟨15, true, (38949/100000)⟩⟩, ⟨.polynomial 40, [23, 80, 9], ⟨58, true, (460887/1000000)⟩⟩, ⟨.polynomial 41, [12, 81, 27], ⟨18, true, (97673/250000)⟩⟩, ⟨.polynomial 42, [14, 26, 71], ⟨123, true, (75031/200000)⟩⟩, ⟨.polynomial 1, [80, 79, 13], ⟨245, true, (380243/1000000)⟩⟩, ⟨.polynomial 43, [50, 10, 69], ⟨125, true, (444827/1000000)⟩⟩, ⟨.polynomial 44, [81, 23, 14], ⟨258, true, (382623/1000000)⟩⟩, ⟨.polynomial 45, [71, 47, 10], ⟨156, true, (186821/500000)⟩⟩]
def state33 : List Endpoint := [⟨156, true, (186821/500000)⟩, ⟨258, true, (382623/1000000)⟩, ⟨125, true, (444827/1000000)⟩, ⟨245, true, (380243/1000000)⟩, ⟨123, true, (75031/200000)⟩, ⟨18, true, (97673/250000)⟩, ⟨58, true, (460887/1000000)⟩, ⟨15, true, (38949/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [72, 20, 10], ⟨158, true, (401527/1000000)⟩⟩, ⟨.polynomial 3, [5, 80, 87, 81, 65], ⟨138, true, (116567/1000000)⟩⟩, ⟨.polynomial 55, [91, 1, 8, 74, 68], ⟨578, true, (121523/1000000)⟩⟩, ⟨.polynomial 46, [27, 30, 10, 83, 62], ⟨14, true, (83741/250000)⟩⟩, ⟨.polynomial 57, [28, 73, 92, 16, 59], ⟨139, true, (6539/50000)⟩⟩, ⟨.polynomial 47, [10, 74, 93, 15, 60], ⟨189, true, (709/6250)⟩⟩, ⟨.polynomial 9, [86, 6, 82, 33, 65], ⟨146, true, (224759/1000000)⟩⟩, ⟨.polynomial 58, [87, 76, 2, 39, 28], ⟨149, true, (99557/1000000)⟩⟩]
def state34 : List Endpoint := [⟨149, true, (99557/1000000)⟩, ⟨146, true, (224759/1000000)⟩, ⟨189, true, (709/6250)⟩, ⟨139, true, (6539/50000)⟩, ⟨14, true, (83741/250000)⟩, ⟨578, true, (121523/1000000)⟩, ⟨138, true, (116567/1000000)⟩, ⟨158, true, (401527/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨149, true, (99557/1000000)⟩, ⟨146, true, (224759/1000000)⟩, ⟨189, true, (709/6250)⟩, ⟨139, true, (6539/50000)⟩, ⟨14, true, (83741/250000)⟩, ⟨578, true, (121523/1000000)⟩, ⟨138, true, (116567/1000000)⟩, ⟨156, true, (186821/500000)⟩, ⟨258, true, (382623/1000000)⟩, ⟨125, true, (444827/1000000)⟩, ⟨245, true, (380243/1000000)⟩, ⟨58, true, (460887/1000000)⟩, ⟨15, true, (38949/100000)⟩, ⟨48, true, (32589/100000)⟩, ⟨148, true, (3018/15625)⟩, ⟨178, true, (187477/1000000)⟩, ⟨17, true, (20349/100000)⟩, ⟨368, true, (95491/1000000)⟩, ⟨568, true, (192971/1000000)⟩, ⟨456, true, (194243/1000000)⟩, ⟨16, true, (11241/62500)⟩, ⟨236, true, (127837/1000000)⟩, ⟨13, true, (97289/250000)⟩, ⟨567, true, (49747/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 32, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [53, 62, 7, 66, 51, 11, 40], ⟨356, true, (84363/500000)⟩⟩, ⟨.polynomial 49, [52, 9, 18, 10, 7, 59, 39], ⟨168, true, (23613/200000)⟩⟩, ⟨.polynomial 50, [46, 12, 50, 11, 2, 30, 37], ⟨147, true, (115987/1000000)⟩⟩, ⟨.polynomial 12, [56, 72, 15, 24, 25, 61, 46], ⟨126, true, (77251/500000)⟩⟩, ⟨.polynomial 51, [75, 11, 8, 62, 74, 23, 40], ⟨56, true, (87543/500000)⟩⟩, ⟨.polynomial 25, [0, 67, 23], ⟨58, true, (461057/1000000)⟩⟩, ⟨.polynomial 53, [27, 2, 57], ⟨123, true, (375339/1000000)⟩⟩, ⟨.polynomial 31, [57, 4, 54], ⟨145, true, (301987/1000000)⟩⟩]
def state35 : List Endpoint := [⟨145, true, (301987/1000000)⟩, ⟨123, true, (375339/1000000)⟩, ⟨58, true, (461057/1000000)⟩, ⟨56, true, (87543/500000)⟩, ⟨126, true, (77251/500000)⟩, ⟨147, true, (115987/1000000)⟩, ⟨168, true, (23613/200000)⟩, ⟨356, true, (84363/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 32, [55, 13, 23], ⟨158, true, (201/500)⟩⟩, ⟨.polynomial 56, [30, 34], ⟨268, true, (96721/1000000)⟩⟩, ⟨.polynomial 34, [22], ⟨13, true, (38949/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 10, 6, 78, 74, 14, 57], ⟨169, true, (50273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [54, 63, 32, 79, 25, 66, 26], ⟨468, true, (139929/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [54, 60, 29, 77, 2, 47], ⟨137, false, (114919/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [55, 61, 30, 78, 8, 5], ⟨578, true, (60807/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 13, 77, 35, 87, 8, 76], ⟨236, true, (127871/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (127871/1000000)⟩, ⟨578, true, (60807/500000)⟩, ⟨137, false, (114919/200000)⟩, ⟨468, true, (139929/1000000)⟩, ⟨169, true, (50273/500000)⟩, ⟨13, true, (38949/100000)⟩, ⟨268, true, (96721/1000000)⟩, ⟨158, true, (201/500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [54, 15, 74, 0, 86, 5, 28], ⟨16, true, (2812/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [54, 68, 13, 1, 27, 73, 9], ⟨456, true, (194263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [55, 69, 14, 2, 26, 70, 9], ⟨568, true, (96839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 20, 15, 78, 80, 73, 25], ⟨368, true, (191/2000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [53, 65, 47, 49, 9, 32, 83], ⟨17, true, (101807/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [52, 66, 69, 71, 81, 30, 78], ⟨127, true, (122649/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [53, 67, 70, 72, 77, 75, 25], ⟨137, true, (8673/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [54, 68, 71, 73, 24, 30, 11], ⟨167, true, (181291/1000000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (181291/1000000)⟩, ⟨137, true, (8673/31250)⟩, ⟨127, true, (122649/500000)⟩, ⟨17, true, (101807/500000)⟩, ⟨368, true, (191/2000)⟩, ⟨568, true, (96839/500000)⟩, ⟨456, true, (194263/1000000)⟩, ⟨16, true, (2812/15625)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [55, 69, 72, 74, 38, 15, 26], ⟨178, true, (47071/250000)⟩⟩, ⟨.polynomial 37, [38, 65], ⟨148, true, (193217/1000000)⟩⟩, ⟨.polynomial 39, [91, 88, 13], ⟨48, true, (325929/1000000)⟩⟩, ⟨.polynomial 0, [91, 6, 74], ⟨15, true, (194807/500000)⟩⟩, ⟨.polynomial 40, [23, 90, 9], ⟨58, true, (115441/250000)⟩⟩, ⟨.polynomial 42, [13, 25, 80], ⟨123, true, (375373/1000000)⟩⟩, ⟨.polynomial 1, [89, 88, 12], ⟨245, true, (380263/1000000)⟩⟩, ⟨.polynomial 43, [59, 9, 78], ⟨125, true, (44483/100000)⟩⟩]
def state38 : List Endpoint := [⟨125, true, (44483/100000)⟩, ⟨245, true, (380263/1000000)⟩, ⟨123, true, (375373/1000000)⟩, ⟨58, true, (115441/250000)⟩, ⟨15, true, (194807/500000)⟩, ⟨48, true, (325929/1000000)⟩, ⟨148, true, (193217/1000000)⟩, ⟨178, true, (47071/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨125, true, (44483/100000)⟩, ⟨245, true, (380263/1000000)⟩, ⟨123, true, (375373/1000000)⟩, ⟨58, true, (115441/250000)⟩, ⟨15, true, (194807/500000)⟩, ⟨48, true, (325929/1000000)⟩, ⟨148, true, (193217/1000000)⟩, ⟨178, true, (47071/250000)⟩, ⟨167, true, (181291/1000000)⟩, ⟨137, true, (8673/31250)⟩, ⟨17, true, (101807/500000)⟩, ⟨368, true, (191/2000)⟩, ⟨568, true, (96839/500000)⟩, ⟨456, true, (194263/1000000)⟩, ⟨16, true, (2812/15625)⟩, ⟨236, true, (127871/1000000)⟩, ⟨578, true, (60807/500000)⟩, ⟨137, false, (114919/200000)⟩, ⟨13, true, (38949/100000)⟩, ⟨268, true, (96721/1000000)⟩, ⟨145, true, (301987/1000000)⟩, ⟨147, true, (115987/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 29, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [57, 19, 12], ⟨258, true, (383399/1000000)⟩⟩, ⟨.polynomial 45, [47, 23, 9], ⟨156, true, (74757/200000)⟩⟩, ⟨.polynomial 54, [48, 18, 9], ⟨158, true, (201449/500000)⟩⟩, ⟨.polynomial 3, [5, 56, 63, 57, 41], ⟨138, true, (58299/500000)⟩⟩, ⟨.polynomial 55, [67, 1, 7, 50, 44], ⟨578, true, (1523/12500)⟩⟩, ⟨.polynomial 46, [23, 25, 9, 59, 38], ⟨14, true, (20947/62500)⟩⟩, ⟨.polynomial 57, [24, 49, 68, 15, 35], ⟨139, true, (65437/500000)⟩⟩, ⟨.polynomial 9, [61, 5, 57, 27, 40], ⟨146, true, (44967/200000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (44967/200000)⟩, ⟨139, true, (65437/500000)⟩, ⟨14, true, (20947/62500)⟩, ⟨578, true, (1523/12500)⟩, ⟨138, true, (58299/500000)⟩, ⟨158, true, (201449/500000)⟩, ⟨156, true, (74757/200000)⟩, ⟨258, true, (383399/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 58, [62, 51, 1, 29, 25], ⟨149, true, (99589/1000000)⟩⟩, ⟨.polynomial 48, [61, 70, 7, 74, 59, 12, 48], ⟨356, true, (42213/250000)⟩⟩, ⟨.polynomial 49, [60, 9, 21, 10, 6, 67, 47], ⟨168, true, (11817/100000)⟩⟩, ⟨.polynomial 50, [54, 12, 58, 11, 2, 38, 45], ⟨147, true, (23199/200000)⟩⟩, ⟨.polynomial 12, [64, 80, 16, 27, 30, 69, 54], ⟨126, true, (154571/1000000)⟩⟩, ⟨.polynomial 51, [83, 11, 7, 70, 82, 26, 48], ⟨56, true, (87577/500000)⟩⟩, ⟨.polynomial 53, [29, 1, 64], ⟨123, true, (187721/500000)⟩⟩, ⟨.polynomial 31, [64, 3, 61], ⟨145, true, (60399/200000)⟩⟩]
def state40 : List Endpoint := [⟨145, true, (60399/200000)⟩, ⟨123, true, (187721/500000)⟩, ⟨56, true, (87577/500000)⟩, ⟨126, true, (154571/1000000)⟩, ⟨147, true, (23199/200000)⟩, ⟨168, true, (11817/100000)⟩, ⟨356, true, (42213/250000)⟩, ⟨149, true, (99589/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 32, [62, 11, 23], ⟨158, true, (100781/250000)⟩⟩, ⟨.polynomial 56, [32, 41], ⟨268, true, (48373/500000)⟩⟩, ⟨.polynomial 34, [22], ⟨13, true, (194807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 9, 5, 85, 81, 12, 64], ⟨169, true, (12571/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [61, 70, 34, 86, 25, 73, 26], ⟨468, true, (17493/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [61, 67, 31, 84, 2, 54], ⟨137, false, (287289/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 11, 83, 36, 93, 7, 82], ⟨236, true, (127883/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [60, 13, 80, 0, 92, 4, 27], ⟨16, true, (180009/1000000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (180009/1000000)⟩, ⟨236, true, (127883/1000000)⟩, ⟨137, false, (287289/500000)⟩, ⟨468, true, (17493/125000)⟩, ⟨169, true, (12571/125000)⟩, ⟨13, true, (194807/500000)⟩, ⟨268, true, (48373/500000)⟩, ⟨158, true, (100781/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [60, 74, 11, 1, 25, 79, 8], ⟨456, true, (19427/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [61, 75, 12, 2, 24, 76, 8], ⟨568, true, (194011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 18, 13, 84, 86, 79, 22], ⟨368, true, (95503/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 71, 53, 55, 8, 31, 89], ⟨17, true, (203661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [58, 72, 75, 77, 87, 28, 84], ⟨127, true, (245299/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [59, 73, 76, 78, 83, 81, 22], ⟨137, true, (34699/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [60, 74, 77, 79, 22, 28, 10], ⟨167, true, (181349/1000000)⟩⟩, ⟨.polynomial 37, [36, 70], ⟨148, true, (4831/25000)⟩⟩]
def state42 : List Endpoint := [⟨148, true, (4831/25000)⟩, ⟨167, true, (181349/1000000)⟩, ⟨137, true, (34699/125000)⟩, ⟨127, true, (245299/1000000)⟩, ⟨17, true, (203661/1000000)⟩, ⟨368, true, (95503/1000000)⟩, ⟨568, true, (194011/1000000)⟩, ⟨456, true, (19427/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨148, true, (4831/25000)⟩, ⟨167, true, (181349/1000000)⟩, ⟨137, true, (34699/125000)⟩, ⟨127, true, (245299/1000000)⟩, ⟨17, true, (203661/1000000)⟩, ⟨368, true, (95503/1000000)⟩, ⟨568, true, (194011/1000000)⟩, ⟨456, true, (19427/100000)⟩, ⟨16, true, (180009/1000000)⟩, ⟨236, true, (127883/1000000)⟩, ⟨137, false, (287289/500000)⟩, ⟨468, true, (17493/125000)⟩, ⟨13, true, (194807/500000)⟩, ⟨268, true, (48373/500000)⟩, ⟨56, true, (87577/500000)⟩, ⟨126, true, (154571/1000000)⟩, ⟨147, true, (23199/200000)⟩, ⟨567, true, (49747/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 39, [55, 52, 11], ⟨48, true, (40743/125000)⟩⟩, ⟨.polynomial 0, [55, 5, 40], ⟨15, true, (389661/1000000)⟩⟩, ⟨.polynomial 40, [16, 54, 8], ⟨58, true, (92433/200000)⟩⟩, ⟨.polynomial 42, [12, 18, 46], ⟨123, true, (187727/500000)⟩⟩, ⟨.polynomial 1, [53, 52, 11], ⟨245, true, (38027/100000)⟩⟩, ⟨.polynomial 43, [26, 8, 44], ⟨125, true, (444831/1000000)⟩⟩, ⟨.polynomial 44, [54, 19, 12], ⟨258, true, (383757/1000000)⟩⟩, ⟨.polynomial 45, [46, 24, 8], ⟨156, true, (373843/1000000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (373843/1000000)⟩, ⟨258, true, (383757/1000000)⟩, ⟨125, true, (444831/1000000)⟩, ⟨245, true, (38027/100000)⟩, ⟨123, true, (187727/500000)⟩, ⟨58, true, (92433/200000)⟩, ⟨15, true, (389661/1000000)⟩, ⟨48, true, (40743/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 3, [4, 53, 59, 54, 39], ⟨138, true, (116609/1000000)⟩⟩, ⟨.polynomial 57, [21, 45, 62, 11, 32], ⟨139, true, (13091/100000)⟩⟩, ⟨.polynomial 58, [56, 46, 0, 26, 20], ⟨149, true, (99601/1000000)⟩⟩, ⟨.polynomial 48, [55, 63, 3, 67, 54, 8, 43], ⟨356, true, (168909/1000000)⟩⟩, ⟨.polynomial 49, [55, 5, 17, 6, 3, 60, 42], ⟨168, true, (118217/1000000)⟩⟩, ⟨.polynomial 50, [49, 8, 53, 7, 2, 34, 41], ⟨147, true, (115997/1000000)⟩⟩, ⟨.polynomial 12, [58, 73, 12, 23, 26, 62, 49], ⟨126, true, (38649/250000)⟩⟩, ⟨.polynomial 53, [24, 0, 58], ⟨123, true, (375479/1000000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (375479/1000000)⟩, ⟨126, true, (38649/250000)⟩, ⟨147, true, (115997/1000000)⟩, ⟨168, true, (118217/1000000)⟩, ⟨356, true, (168909/1000000)⟩, ⟨149, true, (99601/1000000)⟩, ⟨139, true, (13091/100000)⟩, ⟨138, true, (116609/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 31, [58, 2, 55], ⟨145, true, (301997/1000000)⟩⟩, ⟨.polynomial 34, [15], ⟨13, true, (389661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [52, 61, 26, 75, 17, 63, 18], ⟨468, true, (139949/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [52, 58, 23, 73, 1, 46], ⟨137, false, (574571/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 7, 72, 28, 81, 4, 71], ⟨236, true, (7993/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [51, 9, 69, 0, 81, 3, 19], ⟨16, true, (7201/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [51, 65, 7, 1, 17, 69, 5], ⟨456, true, (194273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 60, 43, 45, 5, 21, 76], ⟨17, true, (101839/500000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (101839/500000)⟩, ⟨456, true, (194273/1000000)⟩, ⟨16, true, (7201/40000)⟩, ⟨236, true, (7993/62500)⟩, ⟨137, false, (574571/1000000)⟩, ⟨468, true, (139949/1000000)⟩, ⟨13, true, (389661/1000000)⟩, ⟨145, true, (301997/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨17, true, (101839/500000)⟩, ⟨456, true, (194273/1000000)⟩, ⟨16, true, (7201/40000)⟩, ⟨236, true, (7993/62500)⟩, ⟨137, false, (574571/1000000)⟩, ⟨468, true, (139949/1000000)⟩, ⟨13, true, (389661/1000000)⟩, ⟨147, true, (115997/1000000)⟩, ⟨139, true, (13091/100000)⟩, ⟨125, true, (444831/1000000)⟩, ⟨48, true, (40743/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨257, true, (26633/250000)⟩, ⟨357, true, (9419/62500)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (57429471/125500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 10, 14, 18, 23, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [17, 26, 29, 31, 35, 33, 8], ⟨137, true, (138807/500000)⟩⟩, ⟨.polynomial 37, [11, 23], ⟨148, true, (193249/1000000)⟩⟩, ⟨.polynomial 39, [45, 42, 7], ⟨48, true, (325949/1000000)⟩⟩, ⟨.polynomial 0, [45, 3, 31], ⟨15, true, (194839/500000)⟩⟩, ⟨.polynomial 1, [41, 40, 5], ⟨245, true, (380273/1000000)⟩⟩, ⟨.polynomial 57, [11, 30, 46, 4, 21], ⟨139, true, (130923/1000000)⟩⟩, ⟨.polynomial 58, [41, 31, 0, 13, 10], ⟨149, true, (19921/200000)⟩⟩, ⟨.polynomial 50, [32, 2, 36, 16, 0, 21, 28], ⟨147, true, (57999/500000)⟩⟩]
def state46 : List Endpoint := [⟨147, true, (57999/500000)⟩, ⟨149, true, (19921/200000)⟩, ⟨139, true, (130923/1000000)⟩, ⟨245, true, (380273/1000000)⟩, ⟨15, true, (194839/500000)⟩, ⟨48, true, (325949/1000000)⟩, ⟨148, true, (193249/1000000)⟩, ⟨137, true, (138807/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 12, [41, 54, 4, 11, 14, 44, 32], ⟨126, true, (77303/500000)⟩⟩, ⟨.polynomial 59, [54, 34, 5, 22, 15, 35, 29], ⟨79, true, (11373/62500)⟩⟩, ⟨.polynomial 60, [5, 35, 19, 39, 48, 36, 28], ⟨279, true, (13957/62500)⟩⟩, ⟨.polynomial 61, [53, 1, 37], ⟨59, true, (11499/31250)⟩⟩, ⟨.polynomial 53, [15, 3, 44], ⟨123, true, (187747/500000)⟩⟩, ⟨.polynomial 62, [27, 2, 39], ⟨259, true, (105711/250000)⟩⟩, ⟨.polynomial 31, [45, 6, 42], ⟨145, true, (150999/500000)⟩⟩, ⟨.polynomial 34, [11], ⟨13, true, (194839/500000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (194839/500000)⟩, ⟨145, true, (150999/500000)⟩, ⟨259, true, (105711/250000)⟩, ⟨123, true, (187747/500000)⟩, ⟨59, true, (11499/31250)⟩, ⟨279, true, (13957/62500)⟩, ⟨79, true, (11373/62500)⟩, ⟨126, true, (77303/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨13, true, (194839/500000)⟩, ⟨145, true, (150999/500000)⟩, ⟨259, true, (105711/250000)⟩, ⟨123, true, (187747/500000)⟩, ⟨59, true, (11499/31250)⟩, ⟨279, true, (13957/62500)⟩, ⟨147, true, (57999/500000)⟩, ⟨15, true, (194839/500000)⟩, ⟨48, true, (325949/1000000)⟩, ⟨148, true, (193249/1000000)⟩, ⟨16, true, (7201/40000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (43163/100000)⟩, ⟨379, true, (93963/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 8, 12, 13, 14, 18, 27, 28, 29, 31, 35, 39, 41, 42, 43, 44, 45, 46, 48, 50, 52, 55, 56, 57, 58, 60, 63, 64] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 63, [1], ⟨134, false, (349001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [17, 24, 11, 31, 9, 25, 10], ⟨468, true, (139951/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [17, 20, 15, 16, 2, 9, 30], ⟨17, true, (40737/200000)⟩⟩]
def state48 : List Endpoint := [⟨17, true, (40737/200000)⟩, ⟨468, true, (139951/1000000)⟩, ⟨134, false, (349001/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-194839/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-325949/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-11499/31250),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-187747/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-105711/250000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((349001/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-43163/100000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((721/1000),[]), (1,[3, 12])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-139951/1000000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-40737/200000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-13957/62500),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-57999/500000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor17 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (194839/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((194839/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (325949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((325949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (11499/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((11499/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (187747/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((187747/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (105711/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((105711/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (349001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((349001/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (43163/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((43163/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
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
  · have he := hb (⟨468, true, (139951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((139951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (40737/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((40737/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (13957/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((13957/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (57999/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((57999/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((16619/125000),(79131/200000)), ((25359/200000),(46433/125000)), ((1137/2000),(411413/500000)), ((28631/62500),(657857/1000000)), ((275439/500000),(411413/500000)), ((604421/1000000),(433207/500000)), ((78869/250000),(504991/1000000)), ((7059/31250),(424907/1000000)), ((8749/25000),(591267/1000000)), ((89443/125000),(432911/500000)), ((211/250),1), ((16619/125000),(341893/1000000)), ((25359/200000),(192297/500000)), ((780661/1000000),1)]

def box0 : Box := [((31/251),(431907/1000000)), ((31/251),(220939/500000)), ((55191/100000),(220/251)), ((224727/500000),(220/251)), ((546349/1000000),(220/251)), ((568093/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((13217/62500),(161721/250000)), ((17669/31250),(220/251)), ((715409/1000000),1), ((31/251),(275273/500000)), ((31/251),(453651/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(431907/1000000)⟩, ⟨0,5,true,(568093/1000000)⟩, ⟨1,3,true,(224727/500000)⟩, ⟨2,4,true,(135831/250000)⟩, ⟨2,12,false,(114169/250000)⟩, ⟨3,2,true,(55191/100000)⟩, ⟨4,4,true,(546349/1000000)⟩, ⟨4,12,false,(453651/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppmmpmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(431907/1000000)), ((31/251),(220939/500000)), ((55191/100000),(220/251)), ((224727/500000),(678347/1000000)), ((546349/1000000),(220/251)), ((568093/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((135251/500000),(161721/250000)), ((17669/31250),(220/251)), ((360577/500000),1), ((31/251),(477141/1000000)), ((31/251),(87313/200000)), ((735057/1000000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(360577/500000)⟩, ⟨6,3,false,(401737/500000)⟩, ⟨7,12,false,(88973/200000)⟩, ⟨8,3,false,(678347/1000000)⟩, ⟨8,12,false,(87313/200000)⟩, ⟨9,13,true,(735057/1000000)⟩, ⟨10,11,false,(477141/1000000)⟩, ⟨11,8,true,(135251/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(431907/1000000)), ((31/251),(437269/1000000)), ((55191/100000),(166477/200000)), ((224727/500000),(678347/1000000)), ((546349/1000000),(220/251)), ((568093/1000000),(220/251)), ((308053/1000000),(110777/200000)), ((43301/200000),(116487/250000)), ((346817/1000000),(161721/250000)), ((33531/50000),(220/251)), ((211/250),1), ((31/251),(477141/1000000)), ((31/251),(87313/200000)), ((735057/1000000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(346817/1000000)⟩, ⟨13,9,true,(121469/200000)⟩, ⟨14,1,false,(437269/1000000)⟩, ⟨14,6,true,(308053/1000000)⟩, ⟨15,9,true,(33531/50000)⟩, ⟨16,10,true,(361217/500000)⟩, ⟨17,10,true,(211/250)⟩, ⟨18,2,false,(166477/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((131429/1000000),(400661/1000000)), ((63061/500000),(437269/1000000)), ((55191/100000),(166477/200000)), ((224727/500000),(678347/1000000)), ((546349/1000000),(166477/200000)), ((568093/1000000),(868807/1000000)), ((308053/1000000),(110777/200000)), ((43301/200000),(116487/250000)), ((346817/1000000),(161721/250000)), ((33531/50000),(220/251)), ((211/250),1), ((31/251),(1177/2500)), ((124781/1000000),(87313/200000)), ((735057/1000000),1)]
def cutGroup3 : List Cut := [⟨18,11,false,(1177/2500)⟩, ⟨19,4,false,(166477/200000)⟩, ⟨20,5,false,(868807/1000000)⟩, ⟨21,12,true,(124781/1000000)⟩, ⟨22,1,true,(124781/1000000)⟩, ⟨23,0,true,(131429/1000000)⟩, ⟨24,1,true,(63061/500000)⟩, ⟨0,0,false,(400661/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((131429/1000000),(400661/1000000)), ((63061/500000),(400191/1000000)), ((139579/250000),(166477/200000)), ((224727/500000),(678347/1000000)), ((137107/250000),(166477/200000)), ((23983/40000),(868807/1000000)), ((308053/1000000),(110777/200000)), ((43301/200000),(116487/250000)), ((346817/1000000),(161721/250000)), ((33531/50000),(220/251)), ((211/250),1), ((65839/500000),(176199/500000)), ((63061/500000),(204369/500000)), ((735057/1000000),1)]
def cutGroup4 : List Cut := [⟨0,5,true,(23983/40000)⟩, ⟨1,11,false,(176199/500000)⟩, ⟨2,4,true,(137107/250000)⟩, ⟨2,12,false,(204369/500000)⟩, ⟨25,12,true,(63061/500000)⟩, ⟨26,11,true,(65839/500000)⟩, ⟨3,1,false,(400191/1000000)⟩, ⟨3,2,true,(139579/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((131429/1000000),(400661/1000000)), ((63061/500000),(400191/1000000)), ((139579/250000),(829879/1000000)), ((224727/500000),(333921/500000)), ((274483/500000),(166477/200000)), ((23983/40000),(434161/500000)), ((308053/1000000),(515857/1000000)), ((43301/200000),(86787/200000)), ((346817/1000000),(161721/250000)), ((33531/50000),(220/251)), ((211/250),1), ((65839/500000),(176199/500000)), ((63061/500000),(80151/200000)), ((385987/500000),1)]
def cutGroup5 : List Cut := [⟨4,4,true,(274483/500000)⟩, ⟨5,2,false,(829879/1000000)⟩, ⟨7,12,false,(80151/200000)⟩, ⟨8,3,false,(333921/500000)⟩, ⟨9,5,false,(434161/500000)⟩, ⟨9,13,true,(385987/500000)⟩, ⟨27,6,false,(515857/1000000)⟩, ⟨27,7,false,(86787/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((131429/1000000),(400661/1000000)), ((63061/500000),(386349/1000000)), ((139579/250000),(829879/1000000)), ((224727/500000),(333921/500000)), ((274483/500000),(829879/1000000)), ((23983/40000),(434161/500000)), ((78513/250000),(515857/1000000)), ((44901/200000),(86787/200000)), ((174717/500000),(599121/1000000)), ((703827/1000000),(434161/500000)), ((211/250),1), ((65839/500000),(176199/500000)), ((63061/500000),(80151/200000)), ((385987/500000),1)]
def cutGroup6 : List Cut := [⟨28,9,false,(434161/500000)⟩, ⟨12,8,true,(174717/500000)⟩, ⟨29,8,false,(599121/1000000)⟩, ⟨30,7,true,(44901/200000)⟩, ⟨14,1,false,(386349/1000000)⟩, ⟨14,6,true,(78513/250000)⟩, ⟨15,9,true,(703827/1000000)⟩, ⟨31,4,false,(829879/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((132881/1000000),(400661/1000000)), ((63261/500000),(386349/1000000)), ((139579/250000),(413197/500000)), ((224727/500000),(333921/500000)), ((274483/500000),(413197/500000)), ((23983/40000),(173439/200000)), ((78513/250000),(515857/1000000)), ((44901/200000),(86787/200000)), ((174717/500000),(599121/1000000)), ((703827/1000000),(434161/500000)), ((211/250),1), ((132147/1000000),(176199/500000)), ((63261/500000),(80151/200000)), ((385987/500000),1)]
def cutGroup7 : List Cut := [⟨32,0,true,(132147/1000000)⟩, ⟨33,11,true,(132147/1000000)⟩, ⟨18,2,false,(413197/500000)⟩, ⟨19,4,false,(413197/500000)⟩, ⟨20,5,false,(173439/200000)⟩, ⟨21,12,true,(63261/500000)⟩, ⟨22,1,true,(63261/500000)⟩, ⟨23,0,true,(132881/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((132881/1000000),(79131/200000)), ((15831/125000),(386349/1000000)), ((139579/250000),(413197/500000)), ((28631/62500),(333921/500000)), ((275439/500000),(413197/500000)), ((604421/1000000),(173439/200000)), ((78513/250000),(515857/1000000)), ((44901/200000),(86787/200000)), ((174717/500000),(599121/1000000)), ((703827/1000000),(434161/500000)), ((211/250),1), ((26581/200000),(341893/1000000)), ((15831/125000),(80151/200000)), ((385987/500000),1)]
def cutGroup8 : List Cut := [⟨24,1,true,(15831/125000)⟩, ⟨0,0,false,(79131/200000)⟩, ⟨0,5,true,(604421/1000000)⟩, ⟨1,3,true,(28631/62500)⟩, ⟨1,11,false,(341893/1000000)⟩, ⟨2,4,true,(275439/500000)⟩, ⟨25,12,true,(15831/125000)⟩, ⟨26,11,true,(26581/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((132881/1000000),(79131/200000)), ((15831/125000),(386349/1000000)), ((1137/2000),(206537/250000)), ((28631/62500),(657857/1000000)), ((275439/500000),(413197/500000)), ((604421/1000000),(173419/200000)), ((78513/250000),(515857/1000000)), ((44901/200000),(86787/200000)), ((174717/500000),(599121/1000000)), ((703827/1000000),(434161/500000)), ((211/250),1), ((26581/200000),(341893/1000000)), ((15831/125000),(192297/500000)), ((388791/500000),1)]
def cutGroup9 : List Cut := [⟨3,2,true,(279823/500000)⟩, ⟨5,2,false,(206537/250000)⟩, ⟨7,12,false,(98691/250000)⟩, ⟨8,3,false,(657857/1000000)⟩, ⟨8,12,false,(192297/500000)⟩, ⟨9,5,false,(173419/200000)⟩, ⟨9,13,true,(388791/500000)⟩, ⟨27,2,true,(1137/2000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((132881/1000000),(79131/200000)), ((15831/125000),(386349/1000000)), ((1137/2000),(206537/250000)), ((28631/62500),(657857/1000000)), ((275439/500000),(413197/500000)), ((604421/1000000),(173419/200000)), ((78513/250000),(504991/1000000)), ((7059/31250),(424907/1000000)), ((8749/25000),(591267/1000000)), ((703827/1000000),(432911/500000)), ((211/250),1), ((26581/200000),(341893/1000000)), ((15831/125000),(192297/500000)), ((780661/1000000),1)]
def cutGroup10 : List Cut := [⟨27,6,false,(504991/1000000)⟩, ⟨27,7,false,(424907/1000000)⟩, ⟨28,9,false,(173419/200000)⟩, ⟨34,13,true,(780661/1000000)⟩, ⟨35,9,false,(432911/500000)⟩, ⟨12,8,true,(8749/25000)⟩, ⟨29,8,false,(591267/1000000)⟩, ⟨30,7,true,(7059/31250)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((16619/125000),(79131/200000)), ((15831/125000),(46433/125000)), ((1137/2000),(411413/500000)), ((28631/62500),(657857/1000000)), ((275439/500000),(411413/500000)), ((604421/1000000),(173419/200000)), ((78869/250000),(504991/1000000)), ((7059/31250),(424907/1000000)), ((8749/25000),(591267/1000000)), ((89443/125000),(432911/500000)), ((211/250),1), ((16619/125000),(341893/1000000)), ((15831/125000),(192297/500000)), ((780661/1000000),1)]
def cutGroup11 : List Cut := [⟨14,1,false,(46433/125000)⟩, ⟨14,6,true,(78869/250000)⟩, ⟨15,9,true,(89443/125000)⟩, ⟨31,4,false,(206537/250000)⟩, ⟨32,0,true,(16619/125000)⟩, ⟨33,11,true,(16619/125000)⟩, ⟨18,2,false,(411413/500000)⟩, ⟨19,4,false,(411413/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨20,5,false,(433207/500000)⟩, ⟨21,12,true,(25359/200000)⟩, ⟨22,1,true,(25359/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X))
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  exact coordinate_bounds p hbox hs hstate48


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3203203203/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-82428805033/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-46026251607/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-3610010819/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((2759258157/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-305146221413/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-45122602789/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-8176359503/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-52594238501/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-4224847677/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-180097287819/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-39754193251/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1077830511/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((86577785779/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-817284229/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-5093797303/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (2,7,5) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨156, false, (297250587101/500000000000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨127, false, (256103471949/500000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨245, false, (42433392127/62500000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨59, false, (75436535811/125000000000)⟩, ⟨58, false, (108381/125000)⟩, ⟨56, false, (444877487437/1000000000000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨45, false, (42995832723/62500000000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨34, false, (152850405713/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (39754193251/200000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (200846831719/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (210636547587/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138308013123/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (45122602789/200000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2750332651/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (134920870759/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (71041171003/250000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (297250587101/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((297250587101/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (41604315101/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((41604315101/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (10319580289/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((10319580289/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (696031/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((696031/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (411413/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((411413/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (159981471961/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((159981471961/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (256103471949/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((256103471949/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (696031/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((696031/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (167994003037/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((167994003037/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (42433392127/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((42433392127/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (301525501417/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((301525501417/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (696031/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((696031/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (457888865567/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((457888865567/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (366731/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((366731/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (75436535811/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((75436535811/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (108381/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((108381/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (444877487437/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((444877487437/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (150877900903/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((150877900903/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (104981/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((104981/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (366731/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((366731/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (42995832723/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((42995832723/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (150877900903/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((150877900903/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (411413/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((411413/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (152850405713/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((152850405713/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (39754193251/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-39754193251/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (200846831719/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-200846831719/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (210636547587/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-210636547587/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (138308013123/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-138308013123/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (9680419711/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-9680419711/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (88587/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-88587/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (45122602789/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-45122602789/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2750332651/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2750332651/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (134920870759/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-134920870759/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (71041171003/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-71041171003/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (97149594287/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-97149594287/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (3506609/31250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-3506609/31250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (56152776759/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-56152776759/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [[(-1,[45, 579]), (-1,[57, 459]), (1,[59, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 1 2 4 5 6
def clause : Clause := [[(1,[245, 16]), (-1,[456, 12]), (-1,[256, 14]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (-1,[158, 46]), (1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(-1,[15, 479]), (-1,[157, 49]), (1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 9 5 1 7 8
def clause : Clause := [[(-1,[157, 489]), (1,[178, 459]), (-1,[578, 149]), (-1,[158, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 4 5 1
def clause : Clause := [[(-1,[45, 179]), (1,[145, 79]), (-1,[15, 479]), (-1,[14, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(1,[147, 259]), (-1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 6 2 3 1 8
def clause : Clause := [[(-1,[123, 68]), (-1,[138, 26]), (1,[128, 36]), (-1,[238, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 58, 29], ⟨17, false, (52189/125000)⟩⟩, ⟨.polynomial 1, [49, 48, 36], ⟨245, true, (99159/250000)⟩⟩, ⟨.polynomial 2, [48, 47, 31], ⟨125, true, (411613/1000000)⟩⟩, ⟨.polynomial 3, [50, 46, 29], ⟨258, true, (38477/100000)⟩⟩, ⟨.polynomial 4, [67, 57, 66, 61, 22], ⟨56, true, (41117/250000)⟩⟩, ⟨.polynomial 5, [54, 52, 53, 2, 14], ⟨126, true, (13173/100000)⟩⟩, ⟨.polynomial 6, [73, 46, 70, 48, 29], ⟨358, true, (11793/100000)⟩⟩, ⟨.polynomial 7, [59, 47, 57, 48, 19], ⟨138, true, (77487/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (77487/500000)⟩, ⟨358, true, (11793/100000)⟩, ⟨126, true, (13173/100000)⟩, ⟨56, true, (41117/250000)⟩, ⟨258, true, (38477/100000)⟩, ⟨125, true, (411613/1000000)⟩, ⟨245, true, (99159/250000)⟩, ⟨17, false, (52189/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 41, 68, 42, 28], ⟨489, true, (151567/1000000)⟩⟩, ⟨.polynomial 9, [76, 38, 67, 48, 26], ⟨357, true, (85891/500000)⟩⟩, ⟨.polynomial 10, [73, 35, 68, 43, 24], ⟨457, true, (51439/500000)⟩⟩, ⟨.polynomial 11, [69, 39, 68, 40, 28], ⟨578, true, (18133/125000)⟩⟩, ⟨.polynomial 12, [78, 48, 71, 53, 16], ⟨14, true, (258721/1000000)⟩⟩, ⟨.polynomial 13, [79, 40, 67, 52, 30], ⟨139, true, (25649/200000)⟩⟩, ⟨.polynomial 14, [69, 41, 68, 42, 31], ⟨189, true, (104893/1000000)⟩⟩, ⟨.polynomial 15, [64, 39, 59, 47, 21], ⟨149, true, (116759/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (116759/1000000)⟩, ⟨189, true, (104893/1000000)⟩, ⟨139, true, (25649/200000)⟩, ⟨14, true, (258721/1000000)⟩, ⟨578, true, (18133/125000)⟩, ⟨457, true, (51439/500000)⟩, ⟨357, true, (85891/500000)⟩, ⟨489, true, (151567/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [57, 46, 54, 52, 20], ⟨146, true, (195653/1000000)⟩⟩, ⟨.polynomial 17, [52, 86, 64, 4, 65, 76, 26], ⟨16, true, (102509/1000000)⟩⟩, ⟨.polynomial 18, [54, 71, 46, 80, 52, 0, 34], ⟨148, true, (6549/40000)⟩⟩, ⟨.polynomial 19, [60, 72, 2, 83, 57, 80, 32], ⟨346, true, (3167/25000)⟩⟩, ⟨.polynomial 20, [59, 73, 50, 84, 58, 77, 33], ⟨356, true, (181261/1000000)⟩⟩, ⟨.polynomial 21, [59, 17, 58, 18, 13, 68, 32], ⟨168, true, (25423/200000)⟩⟩, ⟨.polynomial 22, [11, 66, 47, 71, 53, 19, 23], ⟨127, true, (47593/200000)⟩⟩, ⟨.polynomial 23, [47, 65, 54, 62, 7, 13, 26], ⟨147, true, (126409/1000000)⟩⟩]
def state2 : List Endpoint := [⟨147, true, (126409/1000000)⟩, ⟨127, true, (47593/200000)⟩, ⟨168, true, (25423/200000)⟩, ⟨356, true, (181261/1000000)⟩, ⟨346, true, (3167/25000)⟩, ⟨148, true, (6549/40000)⟩, ⟨16, true, (102509/1000000)⟩, ⟨146, true, (195653/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [87, 10, 57, 90, 80, 65, 28], ⟨49, true, (39911/125000)⟩⟩, ⟨.polynomial 25, [87, 17, 78, 66, 86, 63, 46], ⟨468, true, (141461/1000000)⟩⟩, ⟨.polynomial 26, [24, 64, 73, 67, 74, 65, 36], ⟨456, true, (27641/125000)⟩⟩, ⟨.polynomial 27, [86, 58, 56, 2, 85, 11, 28], ⟨17, true, (159837/1000000)⟩⟩, ⟨.polynomial 28, [57, 19, 16, 12, 56, 59, 29], ⟨178, true, (164383/1000000)⟩⟩, ⟨.polynomial 29, [99, 58, 78, 87, 98, 18, 48], ⟨257, true, (59083/500000)⟩⟩, ⟨.polynomial 30, [93, 54, 89, 61, 17, 55, 32], ⟨79, true, (166959/1000000)⟩⟩, ⟨.polynomial 31, [65, 0, 88, 62, 92, 56, 51], ⟨789, true, (66623/500000)⟩⟩]
def state3 : List Endpoint := [⟨789, true, (66623/500000)⟩, ⟨79, true, (166959/1000000)⟩, ⟨257, true, (59083/500000)⟩, ⟨178, true, (164383/1000000)⟩, ⟨17, true, (159837/1000000)⟩, ⟨456, true, (27641/125000)⟩, ⟨468, true, (141461/1000000)⟩, ⟨49, true, (39911/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [74, 56, 71, 63, 73, 57, 34], ⟨379, true, (27361/125000)⟩⟩, ⟨.polynomial 33, [95, 86, 7], ⟨48, true, (327461/1000000)⟩⟩, ⟨.polynomial 34, [92, 6, 63], ⟨15, true, (345837/1000000)⟩⟩, ⟨.polynomial 35, [86, 82, 14], ⟨235, true, (367261/1000000)⟩⟩, ⟨.polynomial 36, [84, 83, 9], ⟨245, true, (50891/125000)⟩⟩, ⟨.polynomial 37, [7, 14, 66], ⟨125, true, (449131/1000000)⟩⟩, ⟨.polynomial 38, [27, 14, 67], ⟨145, true, (322287/1000000)⟩⟩, ⟨.polynomial 39, [68, 27, 10], ⟨158, true, (402447/1000000)⟩⟩]
def state4 : List Endpoint := [⟨158, true, (402447/1000000)⟩, ⟨145, true, (322287/1000000)⟩, ⟨125, true, (449131/1000000)⟩, ⟨245, true, (50891/125000)⟩, ⟨235, true, (367261/1000000)⟩, ⟨15, true, (345837/1000000)⟩, ⟨48, true, (327461/1000000)⟩, ⟨379, true, (27361/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨158, true, (402447/1000000)⟩, ⟨145, true, (322287/1000000)⟩, ⟨125, true, (449131/1000000)⟩, ⟨245, true, (50891/125000)⟩, ⟨235, true, (367261/1000000)⟩, ⟨15, true, (345837/1000000)⟩, ⟨48, true, (327461/1000000)⟩, ⟨379, true, (27361/125000)⟩, ⟨789, true, (66623/500000)⟩, ⟨257, true, (59083/500000)⟩, ⟨17, true, (159837/1000000)⟩, ⟨147, true, (126409/1000000)⟩, ⟨168, true, (25423/200000)⟩, ⟨356, true, (181261/1000000)⟩, ⟨346, true, (3167/25000)⟩, ⟨148, true, (6549/40000)⟩, ⟨146, true, (195653/1000000)⟩, ⟨149, true, (116759/1000000)⟩, ⟨189, true, (104893/1000000)⟩, ⟨139, true, (25649/200000)⟩, ⟨457, true, (51439/500000)⟩, ⟨357, true, (85891/500000)⟩, ⟨138, true, (77487/500000)⟩, ⟨358, true, (11793/100000)⟩, ⟨126, true, (13173/100000)⟩, ⟨56, true, (41117/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨156, false, (297250587101/500000000000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨245, false, (42433392127/62500000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨59, false, (75436535811/125000000000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨34, false, (152850405713/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138308013123/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2750332651/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (134920870759/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 67, 69, 71, 74, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 93, 94, 97, 98, 102, 103, 104, 105, 107, 108, 109, 110, 111] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [76, 43], ⟨28, true, (33961/250000)⟩⟩, ⟨.polynomial 41, [6, 28], ⟨16, true, (72429/500000)⟩⟩, ⟨.polynomial 42, [7], ⟨13, true, (345837/1000000)⟩⟩, ⟨.polynomial 43, [4], ⟨134, false, (677713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [51, 18, 73, 76, 9, 59, 5], ⟨156, true, (72459/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [52, 19, 74, 77, 73, 26, 25], ⟨567, true, (53243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [53, 20, 75, 78, 72, 25, 23], ⟨169, true, (4079/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 20, 32, 79, 13, 63, 60], ⟨468, true, (144649/1000000)⟩⟩]
def state5 : List Endpoint := [⟨468, true, (144649/1000000)⟩, ⟨169, true, (4079/40000)⟩, ⟨567, true, (53243/500000)⟩, ⟨156, true, (72459/200000)⟩, ⟨134, false, (677713/1000000)⟩, ⟨13, true, (345837/1000000)⟩, ⟨16, true, (72429/500000)⟩, ⟨28, true, (33961/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [53, 62, 6, 80, 75, 31, 8], ⟨568, true, (56691/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [51, 60, 19, 77, 6, 40], ⟨137, false, (257971/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [52, 61, 20, 78, 80, 11], ⟨457, true, (54773/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [53, 62, 21, 79, 78, 11], ⟨578, true, (7259/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 3, 77, 37, 89, 16, 76], ⟨236, true, (122417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [50, 26, 74, 0, 88, 10, 18], ⟨16, true, (171251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 68, 38, 1, 17, 72, 15], ⟨456, true, (242093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [50, 0, 76, 77, 78, 17], ⟨126, true, (136869/1000000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (136869/1000000)⟩, ⟨456, true, (242093/1000000)⟩, ⟨16, true, (171251/1000000)⟩, ⟨236, true, (122417/1000000)⟩, ⟨578, true, (7259/50000)⟩, ⟨457, true, (54773/500000)⟩, ⟨137, false, (257971/500000)⟩, ⟨568, true, (56691/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 32, 0, 78, 80, 72, 38], ⟨368, true, (99861/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 66, 24, 38, 14, 22, 83], ⟨17, true, (103147/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [46, 67, 70, 7, 81, 20, 78], ⟨127, true, (274777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [47, 68, 71, 8, 76, 74, 38], ⟨137, true, (75693/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [48, 69, 72, 9, 36, 15, 13], ⟨167, true, (36221/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [49, 70, 73, 10, 36, 21, 39], ⟨178, true, (184557/1000000)⟩⟩, ⟨.polynomial 44, [94, 8, 76], ⟨13, true, (357251/1000000)⟩⟩, ⟨.polynomial 45, [92, 88, 15], ⟨48, true, (330649/1000000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (330649/1000000)⟩, ⟨13, true, (357251/1000000)⟩, ⟨178, true, (184557/1000000)⟩, ⟨167, true, (36221/200000)⟩, ⟨137, true, (75693/250000)⟩, ⟨127, true, (274777/1000000)⟩, ⟨17, true, (103147/500000)⟩, ⟨368, true, (99861/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [92, 6, 75], ⟨15, true, (196147/500000)⟩⟩, ⟨.polynomial 46, [11, 90, 37], ⟨18, true, (195683/500000)⟩⟩, ⟨.polynomial 47, [13, 10, 80], ⟨123, true, (176143/500000)⟩⟩, ⟨.polynomial 1, [89, 88, 12], ⟨245, true, (428093/1000000)⟩⟩, ⟨.polynomial 2, [37, 9, 79], ⟨125, true, (485943/1000000)⟩⟩, ⟨.polynomial 3, [90, 88, 20], ⟨258, true, (103191/250000)⟩⟩, ⟨.polynomial 48, [51, 10, 81], ⟨135, true, (283777/500000)⟩⟩, ⟨.polynomial 49, [20, 42, 82], ⟨145, true, (65791/200000)⟩⟩]
def state8 : List Endpoint := [⟨145, true, (65791/200000)⟩, ⟨135, true, (283777/500000)⟩, ⟨258, true, (103191/250000)⟩, ⟨125, true, (485943/1000000)⟩, ⟨245, true, (428093/1000000)⟩, ⟨123, true, (176143/500000)⟩, ⟨18, true, (195683/500000)⟩, ⟨15, true, (196147/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨145, true, (65791/200000)⟩, ⟨135, true, (283777/500000)⟩, ⟨258, true, (103191/250000)⟩, ⟨125, true, (485943/1000000)⟩, ⟨245, true, (428093/1000000)⟩, ⟨123, true, (176143/500000)⟩, ⟨18, true, (195683/500000)⟩, ⟨15, true, (196147/500000)⟩, ⟨48, true, (330649/1000000)⟩, ⟨13, true, (357251/1000000)⟩, ⟨178, true, (184557/1000000)⟩, ⟨167, true, (36221/200000)⟩, ⟨137, true, (75693/250000)⟩, ⟨127, true, (274777/1000000)⟩, ⟨17, true, (103147/500000)⟩, ⟨368, true, (99861/1000000)⟩, ⟨456, true, (242093/1000000)⟩, ⟨16, true, (171251/1000000)⟩, ⟨236, true, (122417/1000000)⟩, ⟨578, true, (7259/50000)⟩, ⟨137, false, (257971/500000)⟩, ⟨568, true, (56691/250000)⟩, ⟨567, true, (53243/500000)⟩, ⟨134, false, (677713/1000000)⟩, ⟨28, true, (33961/250000)⟩, ⟨789, true, (66623/500000)⟩, ⟨257, true, (59083/500000)⟩, ⟨147, true, (126409/1000000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨59, false, (75436535811/125000000000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨34, false, (152850405713/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2750332651/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (134920870759/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 26, 28, 31, 40, 41, 43, 58, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [51, 22, 11], ⟨156, true, (380591/1000000)⟩⟩, ⟨.polynomial 51, [52, 20, 11], ⟨158, true, (422737/1000000)⟩⟩, ⟨.polynomial 7, [7, 57, 64, 58, 40], ⟨138, true, (169859/1000000)⟩⟩, ⟨.polynomial 52, [60, 0, 58, 4, 26], ⟨358, true, (122289/1000000)⟩⟩, ⟨.polynomial 9, [75, 55, 70, 5, 46], ⟨357, true, (173989/1000000)⟩⟩, ⟨.polynomial 53, [73, 56, 71, 5, 47], ⟨457, true, (110573/1000000)⟩⟩, ⟨.polynomial 11, [72, 4, 71, 57, 48], ⟨578, true, (148307/1000000)⟩⟩, ⟨.polynomial 12, [16, 7, 14, 63, 39], ⟨14, true, (93397/250000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (93397/250000)⟩, ⟨578, true, (148307/1000000)⟩, ⟨457, true, (110573/1000000)⟩, ⟨357, true, (173989/1000000)⟩, ⟨358, true, (122289/1000000)⟩, ⟨138, true, (169859/1000000)⟩, ⟨158, true, (422737/1000000)⟩, ⟨156, true, (380591/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [17, 56, 72, 20, 36], ⟨139, true, (73509/500000)⟩⟩, ⟨.polynomial 55, [15, 57, 73, 19, 37], ⟨189, true, (25657/200000)⟩⟩, ⟨.polynomial 16, [66, 9, 64, 10, 42], ⟨146, true, (261059/1000000)⟩⟩, ⟨.polynomial 56, [67, 59, 2, 38, 31], ⟨149, true, (61633/500000)⟩⟩, ⟨.polynomial 57, [20, 10, 18, 65, 53], ⟨148, true, (50797/250000)⟩⟩, ⟨.polynomial 58, [38, 20, 3, 79, 61, 78, 53], ⟨178, true, (189551/1000000)⟩⟩, ⟨.polynomial 19, [70, 77, 3, 83, 68, 22, 53], ⟨346, true, (28647/200000)⟩⟩, ⟨.polynomial 20, [16, 78, 14, 84, 69, 80, 54], ⟨356, true, (198619/1000000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (198619/1000000)⟩, ⟨346, true, (28647/200000)⟩, ⟨178, true, (189551/1000000)⟩, ⟨148, true, (50797/250000)⟩, ⟨149, true, (61633/500000)⟩, ⟨146, true, (261059/1000000)⟩, ⟨189, true, (25657/200000)⟩, ⟨139, true, (73509/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [70, 18, 31, 19, 13, 75, 53], ⟨168, true, (73783/500000)⟩⟩, ⟨.polynomial 59, [65, 21, 69, 20, 5, 43, 51], ⟨147, true, (28611/200000)⟩⟩, ⟨.polynomial 60, [19, 90, 25, 36, 27, 77, 64], ⟨126, true, (16289/100000)⟩⟩, ⟨.polynomial 61, [91, 16, 82, 24, 43, 73, 64], ⟨268, true, (50697/500000)⟩⟩, ⟨.polynomial 25, [87, 17, 83, 76, 28, 74, 65], ⟨468, true, (75857/500000)⟩⟩, ⟨.polynomial 62, [95, 20, 13, 80, 94, 37, 56], ⟨56, true, (97291/500000)⟩⟩, ⟨.polynomial 29, [96, 73, 83, 88, 95, 16, 66], ⟨257, true, (59571/500000)⟩⟩, ⟨.polynomial 32, [80, 71, 24, 75, 79, 72, 53], ⟨379, true, (221469/1000000)⟩⟩]
def state11 : List Endpoint := [⟨379, true, (221469/1000000)⟩, ⟨257, true, (59571/500000)⟩, ⟨56, true, (97291/500000)⟩, ⟨468, true, (75857/500000)⟩, ⟨268, true, (50697/500000)⟩, ⟨126, true, (16289/100000)⟩, ⟨147, true, (28611/200000)⟩, ⟨168, true, (73783/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 33, [91, 87, 3], ⟨48, true, (168857/500000)⟩⟩, ⟨.polynomial 63, [43, 6, 79], ⟨123, true, (378307/1000000)⟩⟩, ⟨.polynomial 37, [3, 39, 77], ⟨125, true, (486919/1000000)⟩⟩, ⟨.polynomial 64, [86, 7, 48], ⟨258, true, (210579/500000)⟩⟩, ⟨.polynomial 65, [23, 40, 79], ⟨135, true, (569761/1000000)⟩⟩, ⟨.polynomial 38, [23, 11, 80], ⟨145, true, (86657/250000)⟩⟩, ⟨.polynomial 39, [81, 23, 16], ⟨158, true, (215429/500000)⟩⟩, ⟨.polynomial 42, [38], ⟨13, true, (196147/500000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (196147/500000)⟩, ⟨158, true, (215429/500000)⟩, ⟨145, true, (86657/250000)⟩, ⟨135, true, (569761/1000000)⟩, ⟨258, true, (210579/500000)⟩, ⟨125, true, (486919/1000000)⟩, ⟨123, true, (378307/1000000)⟩, ⟨48, true, (168857/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 43, [2], ⟨134, false, (163343/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [80, 18, 100, 103, 40, 4, 3], ⟨156, true, (195633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 19, 101, 104, 100, 29, 28], ⟨567, true, (13499/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [82, 20, 102, 105, 99, 26, 23], ⟨169, true, (5291/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 20, 14, 106, 11, 91, 89], ⟨468, true, (15207/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [79, 88, 51, 103, 108, 8], ⟨357, true, (174329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [80, 89, 52, 104, 6, 70], ⟨137, false, (508783/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [81, 90, 53, 105, 107, 9], ⟨457, true, (7081/62500)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (7081/62500)⟩, ⟨137, false, (508783/1000000)⟩, ⟨357, true, (174329/1000000)⟩, ⟨468, true, (15207/100000)⟩, ⟨169, true, (5291/50000)⟩, ⟨567, true, (13499/125000)⟩, ⟨156, true, (195633/500000)⟩, ⟨134, false, (163343/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨457, true, (7081/62500)⟩, ⟨137, false, (508783/1000000)⟩, ⟨357, true, (174329/1000000)⟩, ⟨468, true, (15207/100000)⟩, ⟨169, true, (5291/50000)⟩, ⟨567, true, (13499/125000)⟩, ⟨156, true, (195633/500000)⟩, ⟨134, false, (163343/250000)⟩, ⟨13, true, (196147/500000)⟩, ⟨158, true, (215429/500000)⟩, ⟨145, true, (86657/250000)⟩, ⟨135, true, (569761/1000000)⟩, ⟨258, true, (210579/500000)⟩, ⟨125, true, (486919/1000000)⟩, ⟨123, true, (378307/1000000)⟩, ⟨379, true, (221469/1000000)⟩, ⟨257, true, (59571/500000)⟩, ⟨56, true, (97291/500000)⟩, ⟨126, true, (16289/100000)⟩, ⟨147, true, (28611/200000)⟩, ⟨168, true, (73783/500000)⟩, ⟨356, true, (198619/1000000)⟩, ⟨148, true, (50797/250000)⟩, ⟨146, true, (261059/1000000)⟩, ⟨189, true, (25657/200000)⟩, ⟨139, true, (73509/500000)⟩, ⟨358, true, (122289/1000000)⟩, ⟨138, true, (169859/1000000)⟩, ⟨245, true, (428093/1000000)⟩, ⟨15, true, (196147/500000)⟩, ⟨17, true, (103147/500000)⟩, ⟨16, true, (171251/1000000)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨34, false, (152850405713/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2750332651/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (134920870759/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 27, 29, 30, 31, 36, 37, 44, 47, 54, 57, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [46, 55, 30, 70, 69, 9], ⟨578, true, (74779/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [45, 21, 68, 32, 80, 15, 67], ⟨236, true, (5167/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [44, 23, 65, 0, 79, 10, 31], ⟨16, true, (37707/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [44, 61, 21, 1, 31, 64, 13], ⟨456, true, (252167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 62, 22, 2, 16, 30, 13], ⟨568, true, (9379/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 28, 23, 69, 71, 64, 32], ⟨368, true, (101509/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 59, 21, 8, 14, 35, 74], ⟨17, true, (228221/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [41, 60, 63, 7, 72, 20, 69], ⟨127, true, (35403/125000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (35403/125000)⟩, ⟨17, true, (228221/1000000)⟩, ⟨368, true, (101509/1000000)⟩, ⟨568, true, (9379/40000)⟩, ⟨456, true, (252167/1000000)⟩, ⟨16, true, (37707/200000)⟩, ⟨236, true, (5167/40000)⟩, ⟨578, true, (74779/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [42, 61, 64, 8, 68, 19, 33], ⟨137, true, (316847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [43, 62, 65, 9, 32, 15, 13], ⟨167, true, (25541/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [44, 63, 66, 10, 32, 19, 34], ⟨178, true, (212663/1000000)⟩⟩, ⟨.polynomial 45, [82, 78, 14], ⟨48, true, (33807/100000)⟩⟩, ⟨.polynomial 0, [82, 5, 67], ⟨15, true, (414221/1000000)⟩⟩, ⟨.polynomial 46, [10, 80, 33], ⟨18, true, (429101/1000000)⟩⟩, ⟨.polynomial 47, [12, 32, 72], ⟨123, true, (77013/200000)⟩⟩, ⟨.polynomial 1, [79, 78, 11], ⟨245, true, (438167/1000000)⟩⟩]
def state15 : List Endpoint := [⟨245, true, (438167/1000000)⟩, ⟨123, true, (77013/200000)⟩, ⟨18, true, (429101/1000000)⟩, ⟨15, true, (414221/1000000)⟩, ⟨48, true, (33807/100000)⟩, ⟨178, true, (212663/1000000)⟩, ⟨167, true, (25541/125000)⟩, ⟨137, true, (316847/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 2, [32, 8, 71], ⟨125, true, (247683/500000)⟩⟩, ⟨.polynomial 48, [19, 8, 72], ⟨135, true, (36511/62500)⟩⟩, ⟨.polynomial 49, [18, 37, 73], ⟨145, true, (349351/1000000)⟩⟩, ⟨.polynomial 50, [74, 24, 9], ⟨156, true, (10133/25000)⟩⟩, ⟨.polynomial 51, [75, 19, 9], ⟨158, true, (455221/1000000)⟩⟩, ⟨.polynomial 7, [6, 80, 87, 81, 64], ⟨138, true, (44129/250000)⟩⟩, ⟨.polynomial 52, [83, 0, 81, 4, 29], ⟨358, true, (16377/125000)⟩⟩, ⟨.polynomial 9, [98, 78, 93, 5, 69], ⟨357, true, (3531/20000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (3531/20000)⟩, ⟨358, true, (16377/125000)⟩, ⟨138, true, (44129/250000)⟩, ⟨158, true, (455221/1000000)⟩, ⟨156, true, (10133/25000)⟩, ⟨145, true, (349351/1000000)⟩, ⟨135, true, (36511/62500)⟩, ⟨125, true, (247683/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [96, 79, 94, 5, 70], ⟨457, true, (28429/250000)⟩⟩, ⟨.polynomial 11, [95, 4, 94, 80, 71], ⟨578, true, (4791/31250)⟩⟩, ⟨.polynomial 12, [34, 7, 13, 86, 63], ⟨14, true, (20511/50000)⟩⟩, ⟨.polynomial 54, [35, 79, 95, 18, 60], ⟨139, true, (157959/1000000)⟩⟩, ⟨.polynomial 55, [14, 80, 96, 17, 61], ⟨189, true, (142951/1000000)⟩⟩, ⟨.polynomial 16, [89, 9, 87, 10, 66], ⟨146, true, (277911/1000000)⟩⟩, ⟨.polynomial 56, [90, 82, 2, 49, 31], ⟨149, true, (132887/1000000)⟩⟩, ⟨.polynomial 57, [19, 10, 17, 88, 76], ⟨148, true, (1397/6250)⟩⟩]
def state17 : List Endpoint := [⟨148, true, (1397/6250)⟩, ⟨149, true, (132887/1000000)⟩, ⟨146, true, (277911/1000000)⟩, ⟨189, true, (142951/1000000)⟩, ⟨139, true, (157959/1000000)⟩, ⟨14, true, (20511/50000)⟩, ⟨578, true, (4791/31250)⟩, ⟨457, true, (28429/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨148, true, (1397/6250)⟩, ⟨149, true, (132887/1000000)⟩, ⟨146, true, (277911/1000000)⟩, ⟨189, true, (142951/1000000)⟩, ⟨139, true, (157959/1000000)⟩, ⟨14, true, (20511/50000)⟩, ⟨578, true, (4791/31250)⟩, ⟨457, true, (28429/250000)⟩, ⟨357, true, (3531/20000)⟩, ⟨358, true, (16377/125000)⟩, ⟨138, true, (44129/250000)⟩, ⟨156, true, (10133/25000)⟩, ⟨135, true, (36511/62500)⟩, ⟨125, true, (247683/500000)⟩, ⟨245, true, (438167/1000000)⟩, ⟨123, true, (77013/200000)⟩, ⟨15, true, (414221/1000000)⟩, ⟨48, true, (33807/100000)⟩, ⟨178, true, (212663/1000000)⟩, ⟨137, true, (316847/1000000)⟩, ⟨127, true, (35403/125000)⟩, ⟨17, true, (228221/1000000)⟩, ⟨368, true, (101509/1000000)⟩, ⟨568, true, (9379/40000)⟩, ⟨456, true, (252167/1000000)⟩, ⟨16, true, (37707/200000)⟩, ⟨236, true, (5167/40000)⟩, ⟨13, true, (196147/500000)⟩, ⟨257, true, (59571/500000)⟩, ⟨56, true, (97291/500000)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨34, false, (152850405713/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2750332651/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (134920870759/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 40, 48, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 66, [56, 67, 22, 16, 10, 29, 48], ⟨168, true, (153841/1000000)⟩⟩, ⟨.polynomial 19, [59, 66, 3, 72, 57, 18, 43], ⟨346, true, (29351/200000)⟩⟩, ⟨.polynomial 20, [14, 67, 13, 73, 58, 69, 44], ⟨356, true, (20451/100000)⟩⟩, ⟨.polynomial 59, [53, 17, 57, 16, 4, 31, 40], ⟨147, true, (3687/25000)⟩⟩, ⟨.polynomial 60, [16, 78, 20, 30, 31, 65, 52], ⟨126, true, (175393/1000000)⟩⟩, ⟨.polynomial 61, [79, 15, 70, 20, 35, 61, 52], ⟨268, true, (107471/1000000)⟩⟩, ⟨.polynomial 25, [75, 16, 71, 64, 23, 62, 53], ⟨468, true, (153883/1000000)⟩⟩, ⟨.polynomial 62, [83, 18, 12, 68, 82, 31, 45], ⟨56, true, (207967/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (207967/1000000)⟩, ⟨468, true, (153883/1000000)⟩, ⟨268, true, (107471/1000000)⟩, ⟨126, true, (175393/1000000)⟩, ⟨147, true, (3687/25000)⟩, ⟨356, true, (20451/100000)⟩, ⟨346, true, (29351/200000)⟩, ⟨168, true, (153841/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [84, 61, 71, 76, 83, 15, 54], ⟨257, true, (5977/50000)⟩⟩, ⟨.polynomial 32, [68, 59, 21, 63, 67, 60, 42], ⟨379, true, (44893/200000)⟩⟩, ⟨.polynomial 33, [79, 75, 3], ⟨48, true, (339883/1000000)⟩⟩, ⟨.polynomial 63, [37, 6, 67], ⟨123, true, (6212/15625)⟩⟩, ⟨.polynomial 37, [3, 32, 65], ⟨125, true, (123941/250000)⟩⟩, ⟨.polynomial 64, [74, 7, 36], ⟨258, true, (217473/500000)⟩⟩, ⟨.polynomial 65, [22, 33, 67], ⟨135, true, (586397/1000000)⟩⟩, ⟨.polynomial 38, [22, 11, 68], ⟨145, true, (88549/250000)⟩⟩]
def state19 : List Endpoint := [⟨145, true, (88549/250000)⟩, ⟨135, true, (586397/1000000)⟩, ⟨258, true, (217473/500000)⟩, ⟨125, true, (123941/250000)⟩, ⟨123, true, (6212/15625)⟩, ⟨48, true, (339883/1000000)⟩, ⟨379, true, (44893/200000)⟩, ⟨257, true, (5977/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 39, [69, 22, 34], ⟨158, true, (18359/40000)⟩⟩, ⟨.polynomial 42, [33], ⟨13, true, (414221/1000000)⟩⟩, ⟨.polynomial 43, [2], ⟨134, false, (161451/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 17, 88, 91, 87, 27, 26], ⟨567, true, (108859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 17, 12, 92, 9, 77, 75], ⟨468, true, (154361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 18, 13, 93, 87, 25, 73], ⟨169, true, (54709/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [66, 75, 43, 90, 95, 7], ⟨357, true, (176893/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [67, 76, 44, 91, 5, 58], ⟨137, false, (126351/250000)⟩⟩]
def state20 : List Endpoint := [⟨137, false, (126351/250000)⟩, ⟨357, true, (176893/1000000)⟩, ⟨169, true, (54709/500000)⟩, ⟨468, true, (154361/1000000)⟩, ⟨567, true, (108859/1000000)⟩, ⟨134, false, (161451/250000)⟩, ⟨13, true, (414221/1000000)⟩, ⟨158, true, (18359/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [68, 77, 45, 92, 94, 8], ⟨457, true, (114463/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [69, 78, 46, 93, 92, 8], ⟨578, true, (153891/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 25, 91, 51, 103, 14, 90], ⟨236, true, (131617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [67, 24, 88, 0, 102, 9, 43], ⟨16, true, (196661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [67, 84, 23, 1, 42, 87, 12], ⟨456, true, (128029/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 85, 24, 2, 15, 38, 12], ⟨568, true, (31183/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 32, 25, 92, 94, 87, 40], ⟨368, true, (51123/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [65, 82, 21, 8, 13, 47, 97], ⟨17, true, (239511/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (239511/1000000)⟩, ⟨368, true, (51123/500000)⟩, ⟨568, true, (31183/125000)⟩, ⟨456, true, (128029/500000)⟩, ⟨16, true, (196661/1000000)⟩, ⟨236, true, (131617/1000000)⟩, ⟨578, true, (153891/1000000)⟩, ⟨457, true, (114463/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (239511/1000000)⟩, ⟨368, true, (51123/500000)⟩, ⟨568, true, (31183/125000)⟩, ⟨456, true, (128029/500000)⟩, ⟨16, true, (196661/1000000)⟩, ⟨236, true, (131617/1000000)⟩, ⟨578, true, (153891/1000000)⟩, ⟨457, true, (114463/1000000)⟩, ⟨137, false, (126351/250000)⟩, ⟨357, true, (176893/1000000)⟩, ⟨169, true, (54709/500000)⟩, ⟨468, true, (154361/1000000)⟩, ⟨567, true, (108859/1000000)⟩, ⟨134, false, (161451/250000)⟩, ⟨13, true, (414221/1000000)⟩, ⟨158, true, (18359/40000)⟩, ⟨135, true, (586397/1000000)⟩, ⟨125, true, (123941/250000)⟩, ⟨257, true, (5977/50000)⟩, ⟨56, true, (207967/1000000)⟩, ⟨126, true, (175393/1000000)⟩, ⟨147, true, (3687/25000)⟩, ⟨168, true, (153841/1000000)⟩, ⟨148, true, (1397/6250)⟩, ⟨146, true, (277911/1000000)⟩, ⟨189, true, (142951/1000000)⟩, ⟨139, true, (157959/1000000)⟩, ⟨156, true, (10133/25000)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨34, false, (152850405713/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2750332651/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 23, 24, 27, 28, 31, 32, 34, 35, 36, 43, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [30, 49, 52, 7, 61, 17, 58], ⟨127, true, (285201/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [31, 50, 53, 8, 57, 17, 27], ⟨137, true, (65323/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [32, 51, 54, 9, 26, 29, 12], ⟨167, true, (106613/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [33, 52, 55, 10, 26, 18, 28], ⟨178, true, (231603/1000000)⟩⟩, ⟨.polynomial 45, [70, 67, 15], ⟨48, true, (340361/1000000)⟩⟩, ⟨.polynomial 0, [70, 5, 56], ⟨15, true, (425511/1000000)⟩⟩, ⟨.polynomial 67, [25, 69, 8], ⟨58, true, (550431/1000000)⟩⟩, ⟨.polynomial 46, [11, 70, 29], ⟨18, true, (221751/500000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (221751/500000)⟩, ⟨58, true, (550431/1000000)⟩, ⟨15, true, (425511/1000000)⟩, ⟨48, true, (340361/1000000)⟩, ⟨178, true, (231603/1000000)⟩, ⟨167, true, (106613/500000)⟩, ⟨137, true, (65323/200000)⟩, ⟨127, true, (285201/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 47, [13, 28, 62], ⟨123, true, (40001/100000)⟩⟩, ⟨.polynomial 1, [69, 68, 12], ⟨245, true, (221029/500000)⟩⟩, ⟨.polynomial 2, [28, 9, 61], ⟨125, true, (497741/1000000)⟩⟩, ⟨.polynomial 48, [20, 9, 62], ⟨135, true, (149127/250000)⟩⟩, ⟨.polynomial 49, [19, 33, 63], ⟨145, true, (354943/1000000)⟩⟩, ⟨.polynomial 50, [64, 25, 10], ⟨156, true, (83017/200000)⟩⟩, ⟨.polynomial 51, [65, 20, 10], ⟨158, true, (239247/500000)⟩⟩, ⟨.polynomial 7, [6, 70, 77, 71, 54], ⟨138, true, (5611/31250)⟩⟩]
def state23 : List Endpoint := [⟨138, true, (5611/31250)⟩, ⟨158, true, (239247/500000)⟩, ⟨156, true, (83017/200000)⟩, ⟨145, true, (354943/1000000)⟩, ⟨135, true, (149127/250000)⟩, ⟨125, true, (497741/1000000)⟩, ⟨245, true, (221029/500000)⟩, ⟨123, true, (40001/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 52, [73, 0, 71, 4, 29], ⟨358, true, (3379/25000)⟩⟩, ⟨.polynomial 9, [87, 68, 82, 5, 59], ⟨357, true, (178451/1000000)⟩⟩, ⟨.polynomial 53, [85, 69, 83, 5, 60], ⟨457, true, (57289/500000)⟩⟩, ⟨.polynomial 11, [84, 4, 12, 70, 61], ⟨578, true, (31711/200000)⟩⟩, ⟨.polynomial 12, [34, 7, 14, 76, 53], ⟨14, true, (214493/500000)⟩⟩, ⟨.polynomial 54, [35, 69, 85, 19, 50], ⟨139, true, (165019/1000000)⟩⟩, ⟨.polynomial 55, [14, 70, 86, 18, 51], ⟨189, true, (75189/500000)⟩⟩, ⟨.polynomial 16, [79, 9, 77, 10, 56], ⟨146, true, (284287/1000000)⟩⟩]
def state24 : List Endpoint := [⟨146, true, (284287/1000000)⟩, ⟨189, true, (75189/500000)⟩, ⟨139, true, (165019/1000000)⟩, ⟨14, true, (214493/500000)⟩, ⟨578, true, (31711/200000)⟩, ⟨457, true, (57289/500000)⟩, ⟨357, true, (178451/1000000)⟩, ⟨358, true, (3379/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 56, [80, 72, 2, 45, 32], ⟨149, true, (68609/500000)⟩⟩, ⟨.polynomial 57, [20, 10, 17, 78, 66], ⟨148, true, (235403/1000000)⟩⟩, ⟨.polynomial 66, [80, 19, 27, 20, 10, 45, 72], ⟨168, true, (40117/250000)⟩⟩, ⟨.polynomial 19, [83, 90, 3, 95, 81, 22, 67], ⟨346, true, (148021/1000000)⟩⟩, ⟨.polynomial 20, [16, 91, 14, 96, 82, 21, 68], ⟨356, true, (20893/100000)⟩⟩, ⟨.polynomial 59, [77, 19, 81, 18, 4, 47, 64], ⟨147, true, (149137/1000000)⟩⟩, ⟨.polynomial 60, [18, 101, 24, 35, 44, 89, 76], ⟨126, true, (182301/1000000)⟩⟩, ⟨.polynomial 61, [102, 15, 94, 22, 59, 85, 76], ⟨268, true, (55121/500000)⟩⟩]
def state25 : List Endpoint := [⟨268, true, (55121/500000)⟩, ⟨126, true, (182301/1000000)⟩, ⟨147, true, (149137/1000000)⟩, ⟨356, true, (20893/100000)⟩, ⟨346, true, (148021/1000000)⟩, ⟨168, true, (40117/250000)⟩, ⟨148, true, (235403/1000000)⟩, ⟨149, true, (68609/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 25, [98, 16, 95, 88, 27, 86, 77], ⟨468, true, (9669/62500)⟩⟩, ⟨.polynomial 62, [106, 19, 12, 92, 105, 36, 69], ⟨56, true, (213719/1000000)⟩⟩, ⟨.polynomial 29, [107, 85, 95, 99, 106, 15, 78], ⟨257, true, (2393/20000)⟩⟩, ⟨.polynomial 32, [92, 83, 23, 87, 91, 84, 66], ⟨379, true, (3542/15625)⟩⟩, ⟨.polynomial 33, [102, 99, 3], ⟨48, true, (10647/31250)⟩⟩, ⟨.polynomial 68, [3, 100, 39], ⟨58, true, (556183/1000000)⟩⟩, ⟨.polynomial 63, [43, 7, 92], ⟨123, true, (203459/500000)⟩⟩, ⟨.polynomial 69, [99, 8, 15], ⟨124, true, (139897/250000)⟩⟩]
def state26 : List Endpoint := [⟨124, true, (139897/250000)⟩, ⟨123, true, (203459/500000)⟩, ⟨58, true, (556183/1000000)⟩, ⟨48, true, (10647/31250)⟩, ⟨379, true, (3542/15625)⟩, ⟨257, true, (2393/20000)⟩, ⟨56, true, (213719/1000000)⟩, ⟨468, true, (9669/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨124, true, (139897/250000)⟩, ⟨123, true, (203459/500000)⟩, ⟨58, true, (556183/1000000)⟩, ⟨48, true, (10647/31250)⟩, ⟨379, true, (3542/15625)⟩, ⟨257, true, (2393/20000)⟩, ⟨56, true, (213719/1000000)⟩, ⟨268, true, (55121/500000)⟩, ⟨126, true, (182301/1000000)⟩, ⟨147, true, (149137/1000000)⟩, ⟨356, true, (20893/100000)⟩, ⟨346, true, (148021/1000000)⟩, ⟨168, true, (40117/250000)⟩, ⟨148, true, (235403/1000000)⟩, ⟨146, true, (284287/1000000)⟩, ⟨189, true, (75189/500000)⟩, ⟨139, true, (165019/1000000)⟩, ⟨578, true, (31711/200000)⟩, ⟨457, true, (57289/500000)⟩, ⟨357, true, (178451/1000000)⟩, ⟨358, true, (3379/25000)⟩, ⟨138, true, (5611/31250)⟩, ⟨156, true, (83017/200000)⟩, ⟨245, true, (221029/500000)⟩, ⟨15, true, (425511/1000000)⟩, ⟨178, true, (231603/1000000)⟩, ⟨137, true, (65323/200000)⟩, ⟨127, true, (285201/1000000)⟩, ⟨17, true, (239511/1000000)⟩, ⟨568, true, (31183/125000)⟩, ⟨16, true, (196661/1000000)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨34, false, (152850405713/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 26, 30, 34, 36, 38, 39, 40, 42, 44, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [5, 27, 54], ⟨125, true, (497851/1000000)⟩⟩, ⟨.polynomial 64, [63, 8, 30], ⟨258, true, (226353/500000)⟩⟩, ⟨.polynomial 65, [21, 28, 56], ⟨135, true, (299033/500000)⟩⟩, ⟨.polynomial 38, [21, 12, 57], ⟨145, true, (71343/200000)⟩⟩, ⟨.polynomial 39, [58, 21, 29], ⟨158, true, (241579/500000)⟩⟩, ⟨.polynomial 42, [29], ⟨13, true, (425511/1000000)⟩⟩, ⟨.polynomial 43, [2], ⟨134, false, (128657/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 18, 75, 78, 74, 26, 25], ⟨567, true, (683/6250)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (683/6250)⟩, ⟨134, false, (128657/200000)⟩, ⟨13, true, (425511/1000000)⟩, ⟨158, true, (241579/500000)⟩, ⟨145, true, (71343/200000)⟩, ⟨135, true, (299033/500000)⟩, ⟨258, true, (226353/500000)⟩, ⟨125, true, (497851/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 18, 14, 79, 11, 66, 64], ⟨468, true, (19487/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 19, 15, 80, 75, 25, 62], ⟨169, true, (55853/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [55, 64, 38, 77, 82, 7], ⟨357, true, (178691/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [56, 65, 39, 78, 5, 47], ⟨137, false, (31479/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [57, 66, 40, 79, 81, 8], ⟨457, true, (114851/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [58, 67, 41, 80, 15, 8], ⟨578, true, (1001/6250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 26, 79, 44, 90, 15, 78], ⟨236, true, (132803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [56, 25, 77, 0, 89, 9, 39], ⟨16, true, (200871/1000000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (200871/1000000)⟩, ⟨236, true, (132803/1000000)⟩, ⟨578, true, (1001/6250)⟩, ⟨457, true, (114851/1000000)⟩, ⟨137, false, (31479/62500)⟩, ⟨357, true, (178691/1000000)⟩, ⟨169, true, (55853/500000)⟩, ⟨468, true, (19487/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [56, 73, 24, 1, 39, 76, 12], ⟨456, true, (257561/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [57, 74, 25, 2, 15, 37, 12], ⟨568, true, (130383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 32, 26, 81, 82, 76, 39], ⟨368, true, (51291/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 71, 23, 8, 13, 43, 85], ⟨17, true, (122861/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [53, 72, 75, 7, 20, 19, 81], ⟨127, true, (71949/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [54, 73, 76, 8, 80, 18, 37], ⟨137, true, (333127/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [55, 74, 77, 9, 36, 44, 12], ⟨167, true, (218099/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [56, 75, 78, 10, 36, 18, 38], ⟨178, true, (243771/1000000)⟩⟩]
def state29 : List Endpoint := [⟨178, true, (243771/1000000)⟩, ⟨167, true, (218099/1000000)⟩, ⟨137, true, (333127/1000000)⟩, ⟨127, true, (71949/250000)⟩, ⟨17, true, (122861/500000)⟩, ⟨368, true, (51291/500000)⟩, ⟨568, true, (130383/500000)⟩, ⟨456, true, (257561/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [92, 89, 15], ⟨48, true, (42737/125000)⟩⟩, ⟨.polynomial 0, [92, 5, 79], ⟨15, true, (215861/500000)⟩⟩, ⟨.polynomial 67, [32, 91, 8], ⟨58, true, (113497/200000)⟩⟩, ⟨.polynomial 46, [11, 92, 39], ⟨18, true, (454339/1000000)⟩⟩, ⟨.polynomial 47, [13, 36, 85], ⟨123, true, (51013/125000)⟩⟩, ⟨.polynomial 1, [92, 91, 12], ⟨245, true, (443561/1000000)⟩⟩, ⟨.polynomial 2, [35, 9, 84], ⟨125, true, (250223/500000)⟩⟩, ⟨.polynomial 48, [20, 9, 85], ⟨135, true, (302409/500000)⟩⟩]
def state30 : List Endpoint := [⟨135, true, (302409/500000)⟩, ⟨125, true, (250223/500000)⟩, ⟨245, true, (443561/1000000)⟩, ⟨123, true, (51013/125000)⟩, ⟨18, true, (454339/1000000)⟩, ⟨58, true, (113497/200000)⟩, ⟨15, true, (215861/500000)⟩, ⟨48, true, (42737/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨135, true, (302409/500000)⟩, ⟨125, true, (250223/500000)⟩, ⟨245, true, (443561/1000000)⟩, ⟨123, true, (51013/125000)⟩, ⟨18, true, (454339/1000000)⟩, ⟨58, true, (113497/200000)⟩, ⟨15, true, (215861/500000)⟩, ⟨48, true, (42737/125000)⟩, ⟨178, true, (243771/1000000)⟩, ⟨167, true, (218099/1000000)⟩, ⟨137, true, (333127/1000000)⟩, ⟨127, true, (71949/250000)⟩, ⟨17, true, (122861/500000)⟩, ⟨368, true, (51291/500000)⟩, ⟨568, true, (130383/500000)⟩, ⟨456, true, (257561/1000000)⟩, ⟨16, true, (200871/1000000)⟩, ⟨236, true, (132803/1000000)⟩, ⟨578, true, (1001/6250)⟩, ⟨457, true, (114851/1000000)⟩, ⟨137, false, (31479/62500)⟩, ⟨567, true, (683/6250)⟩, ⟨134, false, (128657/200000)⟩, ⟨13, true, (425511/1000000)⟩, ⟨124, true, (139897/250000)⟩, ⟨257, true, (2393/20000)⟩, ⟨56, true, (213719/1000000)⟩, ⟨147, true, (149137/1000000)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨34, false, (152850405713/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 32, 37, 38, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [19, 27, 51], ⟨145, true, (89247/250000)⟩⟩, ⟨.polynomial 50, [52, 22, 10], ⟨156, true, (420379/1000000)⟩⟩, ⟨.polynomial 51, [53, 20, 10], ⟨158, true, (496931/1000000)⟩⟩, ⟨.polynomial 7, [6, 58, 64, 59, 42], ⟨138, true, (36239/200000)⟩⟩, ⟨.polynomial 52, [61, 0, 59, 4, 26], ⟨358, true, (137343/1000000)⟩⟩, ⟨.polynomial 9, [74, 56, 69, 5, 47], ⟨357, true, (179731/1000000)⟩⟩, ⟨.polynomial 53, [72, 57, 70, 5, 48], ⟨457, true, (114893/1000000)⟩⟩, ⟨.polynomial 11, [71, 4, 12, 58, 49], ⟨578, true, (20503/125000)⟩⟩]
def state31 : List Endpoint := [⟨578, true, (20503/125000)⟩, ⟨457, true, (114893/1000000)⟩, ⟨357, true, (179731/1000000)⟩, ⟨358, true, (137343/1000000)⟩, ⟨138, true, (36239/200000)⟩, ⟨158, true, (496931/1000000)⟩, ⟨156, true, (420379/1000000)⟩, ⟨145, true, (89247/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 12, [31, 7, 14, 64, 41], ⟨14, true, (438567/1000000)⟩⟩, ⟨.polynomial 54, [32, 57, 72, 19, 38], ⟨139, true, (33797/200000)⟩⟩, ⟨.polynomial 55, [14, 58, 73, 18, 39], ⟨189, true, (77751/500000)⟩⟩, ⟨.polynomial 16, [67, 9, 65, 10, 44], ⟨146, true, (287633/1000000)⟩⟩, ⟨.polynomial 56, [68, 60, 2, 39, 32], ⟨149, true, (13941/100000)⟩⟩, ⟨.polynomial 57, [20, 10, 17, 66, 54], ⟨148, true, (244683/1000000)⟩⟩, ⟨.polynomial 66, [68, 19, 27, 20, 10, 40, 60], ⟨168, true, (82513/500000)⟩⟩, ⟨.polynomial 19, [71, 77, 3, 82, 69, 22, 55], ⟨346, true, (148727/1000000)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (148727/1000000)⟩, ⟨168, true, (82513/500000)⟩, ⟨148, true, (244683/1000000)⟩, ⟨149, true, (13941/100000)⟩, ⟨146, true, (287633/1000000)⟩, ⟨189, true, (77751/500000)⟩, ⟨139, true, (33797/200000)⟩, ⟨14, true, (438567/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 20, [16, 78, 14, 83, 70, 21, 56], ⟨356, true, (53239/250000)⟩⟩, ⟨.polynomial 59, [65, 19, 69, 18, 4, 42, 52], ⟨147, true, (75049/500000)⟩⟩, ⟨.polynomial 60, [18, 88, 24, 35, 41, 77, 64], ⟨126, true, (46533/250000)⟩⟩, ⟨.polynomial 61, [89, 15, 81, 22, 47, 73, 64], ⟨268, true, (111743/1000000)⟩⟩, ⟨.polynomial 62, [92, 18, 11, 79, 91, 35, 56], ⟨56, true, (3386/15625)⟩⟩, ⟨.polynomial 29, [93, 72, 45, 85, 92, 14, 65], ⟨257, true, (120897/1000000)⟩⟩, ⟨.polynomial 32, [79, 70, 22, 74, 78, 71, 53], ⟨379, true, (114093/500000)⟩⟩, ⟨.polynomial 68, [2, 85, 37], ⟨58, true, (57047/100000)⟩⟩]
def state33 : List Endpoint := [⟨58, true, (57047/100000)⟩, ⟨379, true, (114093/500000)⟩, ⟨257, true, (120897/1000000)⟩, ⟨56, true, (3386/15625)⟩, ⟨268, true, (111743/1000000)⟩, ⟨126, true, (46533/250000)⟩, ⟨147, true, (75049/500000)⟩, ⟨356, true, (53239/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 63, [41, 5, 78], ⟨123, true, (82387/200000)⟩⟩, ⟨.polynomial 69, [85, 6, 13], ⟨124, true, (113353/200000)⟩⟩, ⟨.polynomial 37, [4, 37, 77], ⟨125, true, (501693/1000000)⟩⟩, ⟨.polynomial 64, [86, 7, 41], ⟨258, true, (465509/1000000)⟩⟩, ⟨.polynomial 65, [22, 38, 79], ⟨135, true, (302929/500000)⟩⟩, ⟨.polynomial 38, [22, 11, 80], ⟨145, true, (357991/1000000)⟩⟩, ⟨.polynomial 39, [81, 22, 38], ⟨158, true, (100159/200000)⟩⟩, ⟨.polynomial 42, [37], ⟨13, true, (215861/500000)⟩⟩]
def state34 : List Endpoint := [⟨13, true, (215861/500000)⟩, ⟨158, true, (100159/200000)⟩, ⟨145, true, (357991/1000000)⟩, ⟨135, true, (302929/500000)⟩, ⟨258, true, (465509/1000000)⟩, ⟨125, true, (501693/1000000)⟩, ⟨124, true, (113353/200000)⟩, ⟨123, true, (82387/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 43, [2], ⟨134, false, (642009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [80, 17, 98, 101, 97, 27, 26], ⟨567, true, (54761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 17, 13, 102, 41, 89, 87], ⟨468, true, (19677/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 18, 14, 103, 98, 25, 85], ⟨169, true, (113011/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [78, 87, 48, 100, 105, 7], ⟨357, true, (179891/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [79, 88, 49, 101, 5, 70], ⟨137, false, (502707/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [80, 89, 50, 102, 104, 8], ⟨457, true, (14381/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [81, 90, 51, 103, 15, 8], ⟨578, true, (165079/1000000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (165079/1000000)⟩, ⟨457, true, (14381/125000)⟩, ⟨137, false, (502707/1000000)⟩, ⟨357, true, (179891/1000000)⟩, ⟨169, true, (113011/1000000)⟩, ⟨468, true, (19677/125000)⟩, ⟨567, true, (54761/500000)⟩, ⟨134, false, (642009/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨578, true, (165079/1000000)⟩, ⟨457, true, (14381/125000)⟩, ⟨137, false, (502707/1000000)⟩, ⟨357, true, (179891/1000000)⟩, ⟨169, true, (113011/1000000)⟩, ⟨468, true, (19677/125000)⟩, ⟨567, true, (54761/500000)⟩, ⟨134, false, (642009/1000000)⟩, ⟨13, true, (215861/500000)⟩, ⟨158, true, (100159/200000)⟩, ⟨145, true, (357991/1000000)⟩, ⟨135, true, (302929/500000)⟩, ⟨258, true, (465509/1000000)⟩, ⟨125, true, (501693/1000000)⟩, ⟨124, true, (113353/200000)⟩, ⟨123, true, (82387/200000)⟩, ⟨379, true, (114093/500000)⟩, ⟨257, true, (120897/1000000)⟩, ⟨56, true, (3386/15625)⟩, ⟨126, true, (46533/250000)⟩, ⟨147, true, (75049/500000)⟩, ⟨356, true, (53239/250000)⟩, ⟨168, true, (82513/500000)⟩, ⟨148, true, (244683/1000000)⟩, ⟨146, true, (287633/1000000)⟩, ⟨189, true, (77751/500000)⟩, ⟨139, true, (33797/200000)⟩, ⟨358, true, (137343/1000000)⟩, ⟨138, true, (36239/200000)⟩, ⟨156, true, (420379/1000000)⟩, ⟨245, true, (443561/1000000)⟩, ⟨15, true, (215861/500000)⟩, ⟨16, true, (200871/1000000)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 28, 29, 30, 35, 36, 38, 42, 46, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [45, 22, 66, 32, 77, 15, 65], ⟨236, true, (133439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [44, 22, 64, 0, 76, 9, 32], ⟨16, true, (50799/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [44, 60, 21, 1, 32, 63, 12], ⟨456, true, (51653/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 61, 22, 2, 15, 30, 12], ⟨568, true, (268373/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 28, 23, 68, 69, 63, 32], ⟨368, true, (25691/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 58, 21, 8, 13, 36, 72], ⟨17, true, (31163/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [41, 59, 62, 7, 20, 19, 68], ⟨127, true, (290259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [42, 60, 63, 8, 67, 18, 33], ⟨137, true, (168531/500000)⟩⟩]
def state36 : List Endpoint := [⟨137, true, (168531/500000)⟩, ⟨127, true, (290259/1000000)⟩, ⟨17, true, (31163/125000)⟩, ⟨368, true, (25691/250000)⟩, ⟨568, true, (268373/1000000)⟩, ⟨456, true, (51653/200000)⟩, ⟨16, true, (50799/250000)⟩, ⟨236, true, (133439/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [43, 61, 64, 9, 32, 37, 12], ⟨167, true, (13797/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [44, 62, 65, 10, 32, 18, 34], ⟨178, true, (252621/1000000)⟩⟩, ⟨.polynomial 45, [79, 76, 15], ⟨48, true, (42927/125000)⟩⟩, ⟨.polynomial 0, [79, 5, 66], ⟨15, true, (54413/125000)⟩⟩, ⟨.polynomial 67, [30, 78, 8], ⟨58, true, (578077/1000000)⟩⟩, ⟨.polynomial 46, [11, 79, 35], ⟨18, true, (230611/500000)⟩⟩, ⟨.polynomial 47, [13, 33, 72], ⟨123, true, (412571/1000000)⟩⟩, ⟨.polynomial 1, [79, 78, 12], ⟨245, true, (88853/200000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (88853/200000)⟩, ⟨123, true, (412571/1000000)⟩, ⟨18, true, (230611/500000)⟩, ⟨58, true, (578077/1000000)⟩, ⟨15, true, (54413/125000)⟩, ⟨48, true, (42927/125000)⟩, ⟨178, true, (252621/1000000)⟩, ⟨167, true, (13797/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 2, [33, 9, 71], ⟨125, true, (126039/250000)⟩⟩, ⟨.polynomial 48, [20, 9, 72], ⟨135, true, (609953/1000000)⟩⟩, ⟨.polynomial 49, [19, 38, 73], ⟨145, true, (179073/500000)⟩⟩, ⟨.polynomial 50, [74, 25, 10], ⟨156, true, (211637/500000)⟩⟩, ⟨.polynomial 51, [75, 20, 10], ⟨158, true, (5107/10000)⟩⟩, ⟨.polynomial 7, [6, 80, 86, 81, 65], ⟨138, true, (182103/1000000)⟩⟩, ⟨.polynomial 52, [83, 0, 81, 4, 29], ⟨358, true, (138611/1000000)⟩⟩, ⟨.polynomial 9, [96, 78, 91, 5, 70], ⟨357, true, (90261/500000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (90261/500000)⟩, ⟨358, true, (138611/1000000)⟩, ⟨138, true, (182103/1000000)⟩, ⟨158, true, (5107/10000)⟩, ⟨156, true, (211637/500000)⟩, ⟨145, true, (179073/500000)⟩, ⟨135, true, (609953/1000000)⟩, ⟨125, true, (126039/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [94, 79, 92, 5, 71], ⟨457, true, (115071/1000000)⟩⟩, ⟨.polynomial 11, [93, 4, 12, 80, 72], ⟨578, true, (83889/500000)⟩⟩, ⟨.polynomial 12, [34, 7, 14, 86, 64], ⟨14, true, (55497/125000)⟩⟩, ⟨.polynomial 54, [35, 79, 94, 19, 61], ⟨139, true, (34249/200000)⟩⟩, ⟨.polynomial 55, [14, 80, 95, 18, 62], ⟨189, true, (159007/1000000)⟩⟩, ⟨.polynomial 16, [89, 9, 87, 10, 67], ⟨146, true, (289467/1000000)⟩⟩, ⟨.polynomial 56, [90, 82, 2, 50, 32], ⟨149, true, (140673/1000000)⟩⟩, ⟨.polynomial 57, [20, 10, 17, 88, 77], ⟨148, true, (125873/500000)⟩⟩]
def state39 : List Endpoint := [⟨148, true, (125873/500000)⟩, ⟨149, true, (140673/1000000)⟩, ⟨146, true, (289467/1000000)⟩, ⟨189, true, (159007/1000000)⟩, ⟨139, true, (34249/200000)⟩, ⟨14, true, (55497/125000)⟩, ⟨578, true, (83889/500000)⟩, ⟨457, true, (115071/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨148, true, (125873/500000)⟩, ⟨149, true, (140673/1000000)⟩, ⟨146, true, (289467/1000000)⟩, ⟨189, true, (159007/1000000)⟩, ⟨139, true, (34249/200000)⟩, ⟨14, true, (55497/125000)⟩, ⟨578, true, (83889/500000)⟩, ⟨457, true, (115071/1000000)⟩, ⟨357, true, (90261/500000)⟩, ⟨358, true, (138611/1000000)⟩, ⟨138, true, (182103/1000000)⟩, ⟨156, true, (211637/500000)⟩, ⟨135, true, (609953/1000000)⟩, ⟨125, true, (126039/250000)⟩, ⟨245, true, (88853/200000)⟩, ⟨123, true, (412571/1000000)⟩, ⟨58, true, (578077/1000000)⟩, ⟨15, true, (54413/125000)⟩, ⟨48, true, (42927/125000)⟩, ⟨178, true, (252621/1000000)⟩, ⟨137, true, (168531/500000)⟩, ⟨127, true, (290259/1000000)⟩, ⟨17, true, (31163/125000)⟩, ⟨368, true, (25691/250000)⟩, ⟨568, true, (268373/1000000)⟩, ⟨456, true, (51653/200000)⟩, ⟨16, true, (50799/250000)⟩, ⟨236, true, (133439/1000000)⟩, ⟨13, true, (215861/500000)⟩, ⟨124, true, (113353/200000)⟩, ⟨257, true, (120897/1000000)⟩, ⟨56, true, (3386/15625)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 40, 46, 49, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 66, [57, 16, 23, 17, 10, 31, 50], ⟨168, true, (83831/500000)⟩⟩, ⟨.polynomial 20, [13, 66, 12, 71, 58, 17, 45], ⟨356, true, (215393/1000000)⟩⟩, ⟨.polynomial 59, [53, 16, 57, 15, 3, 32, 41], ⟨147, true, (151157/1000000)⟩⟩, ⟨.polynomial 60, [15, 76, 20, 30, 31, 65, 53], ⟨126, true, (188329/1000000)⟩⟩, ⟨.polynomial 61, [77, 14, 69, 19, 36, 61, 53], ⟨268, true, (112571/1000000)⟩⟩, ⟨.polynomial 62, [80, 16, 10, 67, 79, 30, 45], ⟨56, true, (218343/1000000)⟩⟩, ⟨.polynomial 29, [81, 60, 35, 73, 80, 13, 54], ⟨257, true, (12183/100000)⟩⟩, ⟨.polynomial 32, [67, 58, 19, 62, 66, 59, 42], ⟨379, true, (229111/1000000)⟩⟩]
def state40 : List Endpoint := [⟨379, true, (229111/1000000)⟩, ⟨257, true, (12183/100000)⟩, ⟨56, true, (218343/1000000)⟩, ⟨268, true, (112571/1000000)⟩, ⟨126, true, (188329/1000000)⟩, ⟨147, true, (151157/1000000)⟩, ⟨356, true, (215393/1000000)⟩, ⟨168, true, (83831/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [2, 73, 32], ⟨58, true, (144929/250000)⟩⟩, ⟨.polynomial 63, [36, 5, 66], ⟨123, true, (25923/62500)⟩⟩, ⟨.polynomial 69, [73, 6, 12], ⟨124, true, (142699/250000)⟩⟩, ⟨.polynomial 37, [4, 32, 65], ⟨125, true, (505089/1000000)⟩⟩, ⟨.polynomial 64, [74, 7, 36], ⟨258, true, (59243/125000)⟩⟩, ⟨.polynomial 65, [21, 33, 67], ⟨135, true, (76323/125000)⟩⟩, ⟨.polynomial 38, [21, 11, 68], ⟨145, true, (89807/250000)⟩⟩, ⟨.polynomial 39, [69, 21, 34], ⟨158, true, (513399/1000000)⟩⟩]
def state41 : List Endpoint := [⟨158, true, (513399/1000000)⟩, ⟨145, true, (89807/250000)⟩, ⟨135, true, (76323/125000)⟩, ⟨258, true, (59243/125000)⟩, ⟨125, true, (505089/1000000)⟩, ⟨124, true, (142699/250000)⟩, ⟨123, true, (25923/62500)⟩, ⟨58, true, (144929/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [33], ⟨13, true, (54413/125000)⟩⟩, ⟨.polynomial 43, [2], ⟨134, false, (160193/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 16, 12, 89, 36, 76, 74], ⟨468, true, (158551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 17, 13, 90, 85, 23, 72], ⟨169, true, (56881/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [67, 1, 85, 88, 87, 27, 26], ⟨567, true, (110159/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [67, 75, 43, 88, 93, 7], ⟨357, true, (9031/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [68, 76, 44, 89, 5, 59], ⟨137, false, (100431/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [69, 77, 45, 90, 92, 8], ⟨457, true, (57619/500000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (57619/500000)⟩, ⟨137, false, (100431/200000)⟩, ⟨357, true, (9031/50000)⟩, ⟨567, true, (110159/1000000)⟩, ⟨169, true, (56881/500000)⟩, ⟨468, true, (158551/1000000)⟩, ⟨134, false, (160193/250000)⟩, ⟨13, true, (54413/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [70, 78, 46, 91, 15, 8], ⟨578, true, (84223/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 24, 90, 51, 101, 15, 89], ⟨236, true, (66899/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [68, 24, 88, 0, 100, 9, 43], ⟨16, true, (204537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [68, 84, 23, 1, 41, 87, 12], ⟨456, true, (51751/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [69, 85, 24, 2, 15, 37, 12], ⟨568, true, (136739/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 31, 25, 92, 93, 87, 39], ⟨368, true, (20573/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [66, 82, 22, 8, 13, 47, 96], ⟨17, true, (62853/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [65, 83, 86, 7, 20, 19, 92], ⟨127, true, (3649/12500)⟩⟩]
def state43 : List Endpoint := [⟨127, true, (3649/12500)⟩, ⟨17, true, (62853/250000)⟩, ⟨368, true, (20573/200000)⟩, ⟨568, true, (136739/500000)⟩, ⟨456, true, (51751/200000)⟩, ⟨16, true, (204537/1000000)⟩, ⟨236, true, (66899/500000)⟩, ⟨578, true, (84223/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨127, true, (3649/12500)⟩, ⟨17, true, (62853/250000)⟩, ⟨368, true, (20573/200000)⟩, ⟨568, true, (136739/500000)⟩, ⟨456, true, (51751/200000)⟩, ⟨16, true, (204537/1000000)⟩, ⟨236, true, (66899/500000)⟩, ⟨578, true, (84223/500000)⟩, ⟨457, true, (57619/500000)⟩, ⟨137, false, (100431/200000)⟩, ⟨357, true, (9031/50000)⟩, ⟨567, true, (110159/1000000)⟩, ⟨169, true, (56881/500000)⟩, ⟨468, true, (158551/1000000)⟩, ⟨134, false, (160193/250000)⟩, ⟨13, true, (54413/125000)⟩, ⟨158, true, (513399/1000000)⟩, ⟨135, true, (76323/125000)⟩, ⟨124, true, (142699/250000)⟩, ⟨257, true, (12183/100000)⟩, ⟨56, true, (218343/1000000)⟩, ⟨126, true, (188329/1000000)⟩, ⟨147, true, (151157/1000000)⟩, ⟨168, true, (83831/500000)⟩, ⟨148, true, (125873/500000)⟩, ⟨146, true, (289467/1000000)⟩, ⟨189, true, (159007/1000000)⟩, ⟨139, true, (34249/200000)⟩, ⟨156, true, (211637/500000)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 25, 26, 28, 29, 31, 32, 34, 35, 36, 43, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [31, 49, 52, 8, 56, 17, 27], ⟨137, true, (42421/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [32, 50, 53, 9, 26, 29, 13], ⟨167, true, (13889/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [33, 51, 54, 10, 26, 18, 28], ⟨178, true, (64739/250000)⟩⟩, ⟨.polynomial 45, [68, 65, 16], ⟨48, true, (344551/1000000)⟩⟩, ⟨.polynomial 0, [68, 5, 55], ⟨15, true, (109353/250000)⟩⟩, ⟨.polynomial 67, [25, 67, 8], ⟨58, true, (584821/1000000)⟩⟩, ⟨.polynomial 46, [11, 68, 29], ⟨18, true, (465199/1000000)⟩⟩, ⟨.polynomial 47, [13, 28, 61], ⟨123, true, (415127/1000000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (415127/1000000)⟩, ⟨18, true, (465199/1000000)⟩, ⟨58, true, (584821/1000000)⟩, ⟨15, true, (109353/250000)⟩, ⟨48, true, (344551/1000000)⟩, ⟨178, true, (64739/250000)⟩, ⟨167, true, (13889/62500)⟩, ⟨137, true, (42421/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 1, [68, 67, 12], ⟨245, true, (88951/200000)⟩⟩, ⟨.polynomial 2, [28, 9, 60], ⟨125, true, (2027/4000)⟩⟩, ⟨.polynomial 48, [20, 9, 61], ⟨135, true, (153247/250000)⟩⟩, ⟨.polynomial 49, [19, 33, 62], ⟨145, true, (71879/200000)⟩⟩, ⟨.polynomial 50, [63, 23, 10], ⟨156, true, (425383/1000000)⟩⟩, ⟨.polynomial 51, [64, 20, 10], ⟨158, true, (260201/500000)⟩⟩, ⟨.polynomial 7, [6, 69, 75, 70, 54], ⟨138, true, (91311/500000)⟩⟩, ⟨.polynomial 52, [72, 0, 70, 4, 29], ⟨358, true, (69731/500000)⟩⟩]
def state45 : List Endpoint := [⟨358, true, (69731/500000)⟩, ⟨138, true, (91311/500000)⟩, ⟨158, true, (260201/500000)⟩, ⟨156, true, (425383/1000000)⟩, ⟨145, true, (71879/200000)⟩, ⟨135, true, (153247/250000)⟩, ⟨125, true, (2027/4000)⟩, ⟨245, true, (88951/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 9, [84, 67, 80, 5, 59], ⟨357, true, (18099/100000)⟩⟩, ⟨.polynomial 53, [83, 68, 81, 5, 60], ⟨457, true, (1801/15625)⟩⟩, ⟨.polynomial 11, [82, 4, 12, 69, 61], ⟨578, true, (21289/125000)⟩⟩, ⟨.polynomial 12, [34, 7, 14, 75, 53], ⟨14, true, (111859/250000)⟩⟩, ⟨.polynomial 54, [35, 68, 83, 19, 50], ⟨139, true, (43139/250000)⟩⟩, ⟨.polynomial 55, [14, 69, 84, 18, 51], ⟨189, true, (20163/125000)⟩⟩, ⟨.polynomial 16, [78, 9, 76, 10, 56], ⟨146, true, (9089/31250)⟩⟩, ⟨.polynomial 56, [79, 71, 2, 45, 32], ⟨149, true, (141583/1000000)⟩⟩]
def state46 : List Endpoint := [⟨149, true, (141583/1000000)⟩, ⟨146, true, (9089/31250)⟩, ⟨189, true, (20163/125000)⟩, ⟨139, true, (43139/250000)⟩, ⟨14, true, (111859/250000)⟩, ⟨578, true, (21289/125000)⟩, ⟨457, true, (1801/15625)⟩, ⟨357, true, (18099/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [20, 10, 17, 77, 66], ⟨148, true, (32087/125000)⟩⟩, ⟨.polynomial 66, [79, 19, 27, 20, 10, 45, 72], ⟨168, true, (84621/500000)⟩⟩, ⟨.polynomial 70, [18, 88, 11, 95, 87, 31, 61], ⟨36, true, (23319/250000)⟩⟩, ⟨.polynomial 20, [16, 89, 14, 94, 81, 21, 68], ⟨356, true, (54239/250000)⟩⟩, ⟨.polynomial 59, [76, 19, 80, 18, 4, 47, 64], ⟨147, true, (151917/1000000)⟩⟩, ⟨.polynomial 60, [18, 98, 24, 35, 44, 88, 76], ⟨126, true, (189609/1000000)⟩⟩, ⟨.polynomial 61, [99, 15, 92, 22, 59, 84, 76], ⟨268, true, (22609/200000)⟩⟩, ⟨.polynomial 62, [102, 18, 11, 90, 101, 35, 68], ⟨56, true, (219481/1000000)⟩⟩]
def state47 : List Endpoint := [⟨56, true, (219481/1000000)⟩, ⟨268, true, (22609/200000)⟩, ⟨126, true, (189609/1000000)⟩, ⟨147, true, (151917/1000000)⟩, ⟨356, true, (54239/250000)⟩, ⟨36, true, (23319/250000)⟩, ⟨168, true, (84621/500000)⟩, ⟨148, true, (32087/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨56, true, (219481/1000000)⟩, ⟨268, true, (22609/200000)⟩, ⟨126, true, (189609/1000000)⟩, ⟨147, true, (151917/1000000)⟩, ⟨356, true, (54239/250000)⟩, ⟨36, true, (23319/250000)⟩, ⟨168, true, (84621/500000)⟩, ⟨148, true, (32087/125000)⟩, ⟨146, true, (9089/31250)⟩, ⟨189, true, (20163/125000)⟩, ⟨139, true, (43139/250000)⟩, ⟨578, true, (21289/125000)⟩, ⟨457, true, (1801/15625)⟩, ⟨357, true, (18099/100000)⟩, ⟨358, true, (69731/500000)⟩, ⟨138, true, (91311/500000)⟩, ⟨156, true, (425383/1000000)⟩, ⟨135, true, (153247/250000)⟩, ⟨245, true, (88951/200000)⟩, ⟨15, true, (109353/250000)⟩, ⟨48, true, (344551/1000000)⟩, ⟨178, true, (64739/250000)⟩, ⟨137, true, (42421/125000)⟩, ⟨127, true, (3649/12500)⟩, ⟨17, true, (62853/250000)⟩, ⟨568, true, (136739/500000)⟩, ⟨16, true, (204537/1000000)⟩, ⟨236, true, (66899/500000)⟩, ⟨124, true, (142699/250000)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 23, 27, 28, 29, 31, 32, 33, 35, 37, 38, 50, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 29, [71, 51, 28, 64, 70, 12, 45], ⟨257, true, (24473/200000)⟩⟩, ⟨.polynomial 32, [58, 49, 18, 53, 57, 50, 33], ⟨379, true, (114829/500000)⟩⟩, ⟨.polynomial 68, [2, 64, 27], ⟨58, true, (585959/1000000)⟩⟩, ⟨.polynomial 63, [30, 5, 57], ⟨123, true, (416407/1000000)⟩⟩, ⟨.polynomial 69, [64, 6, 12], ⟨124, true, (573457/1000000)⟩⟩, ⟨.polynomial 37, [4, 28, 56], ⟨125, true, (101457/200000)⟩⟩, ⟨.polynomial 64, [65, 7, 31], ⟨258, true, (479523/1000000)⟩⟩, ⟨.polynomial 65, [20, 29, 58], ⟨135, true, (306679/500000)⟩⟩]
def state48 : List Endpoint := [⟨135, true, (306679/500000)⟩, ⟨258, true, (479523/1000000)⟩, ⟨125, true, (101457/200000)⟩, ⟨124, true, (573457/1000000)⟩, ⟨123, true, (416407/1000000)⟩, ⟨58, true, (585959/1000000)⟩, ⟨379, true, (114829/500000)⟩, ⟨257, true, (24473/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 38, [20, 11, 59], ⟨145, true, (360181/1000000)⟩⟩, ⟨.polynomial 39, [60, 20, 30], ⟨158, true, (130567/250000)⟩⟩, ⟨.polynomial 42, [29], ⟨13, true, (109353/250000)⟩⟩, ⟨.polynomial 43, [2], ⟨134, false, (639819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 16, 12, 17, 32, 67, 65], ⟨468, true, (79663/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 17, 13, 18, 76, 23, 63], ⟨169, true, (5711/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [58, 1, 76, 79, 78, 26, 25], ⟨567, true, (55321/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [58, 66, 39, 79, 83, 7], ⟨357, true, (181047/1000000)⟩⟩]
def state49 : List Endpoint := [⟨357, true, (181047/1000000)⟩, ⟨567, true, (55321/500000)⟩, ⟨169, true, (5711/50000)⟩, ⟨468, true, (79663/500000)⟩, ⟨134, false, (639819/1000000)⟩, ⟨13, true, (109353/250000)⟩, ⟨158, true, (130567/250000)⟩, ⟨145, true, (360181/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [59, 67, 40, 80, 5, 50], ⟨137, false, (50183/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [60, 68, 41, 81, 83, 8], ⟨457, true, (23077/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [61, 69, 42, 82, 15, 8], ⟨578, true, (6831/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 25, 81, 45, 91, 15, 80], ⟨236, true, (67003/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [59, 24, 79, 0, 90, 9, 39], ⟨16, true, (205327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [59, 75, 23, 1, 39, 78, 12], ⟨456, true, (51821/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [60, 76, 24, 2, 15, 36, 12], ⟨568, true, (276969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 31, 25, 83, 84, 78, 38], ⟨368, true, (51461/500000)⟩⟩]
def state50 : List Endpoint := [⟨368, true, (51461/500000)⟩, ⟨568, true, (276969/1000000)⟩, ⟨456, true, (51821/200000)⟩, ⟨16, true, (205327/1000000)⟩, ⟨236, true, (67003/500000)⟩, ⟨578, true, (6831/40000)⟩, ⟨457, true, (23077/200000)⟩, ⟨137, false, (50183/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [57, 73, 22, 8, 13, 43, 87], ⟨17, true, (126329/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [56, 74, 77, 7, 20, 19, 83], ⟨127, true, (58601/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [57, 75, 78, 8, 82, 18, 36], ⟨137, true, (340713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [58, 76, 79, 9, 35, 43, 13], ⟨167, true, (111629/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [59, 77, 80, 10, 35, 18, 37], ⟨178, true, (52663/200000)⟩⟩, ⟨.polynomial 45, [94, 91, 16], ⟨48, true, (172663/500000)⟩⟩, ⟨.polynomial 0, [94, 5, 81], ⟨15, true, (219329/500000)⟩⟩, ⟨.polynomial 67, [31, 93, 8], ⟨58, true, (11789/20000)⟩⟩]
def state51 : List Endpoint := [⟨58, true, (11789/20000)⟩, ⟨15, true, (219329/500000)⟩, ⟨48, true, (172663/500000)⟩, ⟨178, true, (52663/200000)⟩, ⟨167, true, (111629/500000)⟩, ⟨137, true, (340713/1000000)⟩, ⟨127, true, (58601/200000)⟩, ⟨17, true, (126329/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨58, true, (11789/20000)⟩, ⟨15, true, (219329/500000)⟩, ⟨48, true, (172663/500000)⟩, ⟨178, true, (52663/200000)⟩, ⟨167, true, (111629/500000)⟩, ⟨137, true, (340713/1000000)⟩, ⟨127, true, (58601/200000)⟩, ⟨17, true, (126329/500000)⟩, ⟨368, true, (51461/500000)⟩, ⟨568, true, (276969/1000000)⟩, ⟨456, true, (51821/200000)⟩, ⟨16, true, (205327/1000000)⟩, ⟨236, true, (67003/500000)⟩, ⟨578, true, (6831/40000)⟩, ⟨457, true, (23077/200000)⟩, ⟨137, false, (50183/100000)⟩, ⟨357, true, (181047/1000000)⟩, ⟨567, true, (55321/500000)⟩, ⟨134, false, (639819/1000000)⟩, ⟨13, true, (109353/250000)⟩, ⟨124, true, (573457/1000000)⟩, ⟨257, true, (24473/200000)⟩, ⟨56, true, (219481/1000000)⟩, ⟨126, true, (189609/1000000)⟩, ⟨147, true, (151917/1000000)⟩, ⟨168, true, (84621/500000)⟩, ⟨28, true, (33961/250000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨58, false, (108381/125000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨13, false, (150877900903/250000000000)⟩, ⟨35, false, (411413/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 27, 31, 32, 34, 35, 38, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 46, [11, 59, 25], ⟨18, true, (467569/1000000)⟩⟩, ⟨.polynomial 47, [13, 24, 52], ⟨123, true, (83323/200000)⟩⟩, ⟨.polynomial 1, [59, 58, 12], ⟨245, true, (89021/200000)⟩⟩, ⟨.polynomial 2, [24, 9, 51], ⟨125, true, (50837/100000)⟩⟩, ⟨.polynomial 48, [20, 9, 52], ⟨135, true, (15369/25000)⟩⟩, ⟨.polynomial 49, [19, 29, 53], ⟨145, true, (180151/500000)⟩⟩, ⟨.polynomial 50, [54, 23, 10], ⟨156, true, (4269/10000)⟩⟩, ⟨.polynomial 51, [55, 20, 10], ⟨158, true, (52709/100000)⟩⟩]
def state52 : List Endpoint := [⟨158, true, (52709/100000)⟩, ⟨156, true, (4269/10000)⟩, ⟨145, true, (180151/500000)⟩, ⟨135, true, (15369/25000)⟩, ⟨125, true, (50837/100000)⟩, ⟨245, true, (89021/200000)⟩, ⟨123, true, (83323/200000)⟩, ⟨18, true, (467569/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 7, [6, 60, 66, 61, 45], ⟨138, true, (45731/250000)⟩⟩, ⟨.polynomial 52, [63, 0, 61, 4, 27], ⟨358, true, (140011/1000000)⟩⟩, ⟨.polynomial 9, [75, 58, 71, 5, 50], ⟨357, true, (181263/1000000)⟩⟩, ⟨.polynomial 53, [74, 59, 72, 5, 51], ⟨457, true, (28851/250000)⟩⟩, ⟨.polynomial 11, [73, 4, 12, 60, 52], ⟨578, true, (21507/125000)⟩⟩, ⟨.polynomial 12, [32, 7, 14, 66, 44], ⟨14, true, (112393/250000)⟩⟩, ⟨.polynomial 54, [33, 59, 74, 19, 41], ⟨139, true, (6933/40000)⟩⟩, ⟨.polynomial 55, [14, 60, 75, 18, 42], ⟨189, true, (162803/1000000)⟩⟩]
def state53 : List Endpoint := [⟨189, true, (162803/1000000)⟩, ⟨139, true, (6933/40000)⟩, ⟨14, true, (112393/250000)⟩, ⟨578, true, (21507/125000)⟩, ⟨457, true, (28851/250000)⟩, ⟨357, true, (181263/1000000)⟩, ⟨358, true, (140011/1000000)⟩, ⟨138, true, (45731/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 16, [69, 9, 67, 10, 47], ⟨146, true, (291843/1000000)⟩⟩, ⟨.polynomial 56, [70, 62, 2, 41, 32], ⟨149, true, (142169/1000000)⟩⟩, ⟨.polynomial 57, [20, 10, 17, 68, 57], ⟨148, true, (260079/1000000)⟩⟩, ⟨.polynomial 66, [70, 19, 27, 20, 10, 41, 63], ⟨168, true, (42571/250000)⟩⟩, ⟨.polynomial 70, [18, 79, 11, 86, 78, 31, 52], ⟨36, true, (11697/125000)⟩⟩, ⟨.polynomial 20, [16, 80, 14, 85, 72, 21, 59], ⟨356, true, (217999/1000000)⟩⟩, ⟨.polynomial 59, [67, 19, 71, 18, 4, 43, 55], ⟨147, true, (19049/125000)⟩⟩, ⟨.polynomial 60, [18, 89, 24, 35, 42, 79, 67], ⟨126, true, (190361/1000000)⟩⟩]
def state54 : List Endpoint := [⟨126, true, (190361/1000000)⟩, ⟨147, true, (19049/125000)⟩, ⟨356, true, (217999/1000000)⟩, ⟨36, true, (11697/125000)⟩, ⟨168, true, (42571/250000)⟩, ⟨148, true, (260079/1000000)⟩, ⟨149, true, (142169/1000000)⟩, ⟨146, true, (291843/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 61, [90, 15, 83, 22, 50, 75, 67], ⟨268, true, (113321/1000000)⟩⟩, ⟨.polynomial 62, [93, 18, 11, 81, 92, 35, 59], ⟨56, true, (11013/50000)⟩⟩, ⟨.polynomial 29, [94, 74, 46, 87, 93, 14, 68], ⟨257, true, (767/6250)⟩⟩, ⟨.polynomial 32, [81, 72, 22, 76, 80, 73, 56], ⟨379, true, (229977/1000000)⟩⟩, ⟨.polynomial 68, [2, 87, 37], ⟨58, true, (590229/1000000)⟩⟩, ⟨.polynomial 63, [41, 5, 80], ⟨123, true, (417367/1000000)⟩⟩, ⟨.polynomial 69, [87, 6, 13], ⟨124, true, (143801/250000)⟩⟩, ⟨.polynomial 37, [4, 37, 79], ⟨125, true, (20349/40000)⟩⟩]
def state55 : List Endpoint := [⟨125, true, (20349/40000)⟩, ⟨124, true, (143801/250000)⟩, ⟨123, true, (417367/1000000)⟩, ⟨58, true, (590229/1000000)⟩, ⟨379, true, (229977/1000000)⟩, ⟨257, true, (767/6250)⟩, ⟨56, true, (11013/50000)⟩, ⟨268, true, (113321/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 64, [88, 7, 41], ⟨258, true, (48329/100000)⟩⟩, ⟨.polynomial 65, [22, 38, 81], ⟨135, true, (9609/15625)⟩⟩, ⟨.polynomial 38, [22, 11, 82], ⟨145, true, (90199/250000)⟩⟩, ⟨.polynomial 39, [83, 22, 38], ⟨158, true, (528371/1000000)⟩⟩, ⟨.polynomial 42, [37], ⟨13, true, (219329/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 15, 11, 16, 39, 89, 87], ⟨468, true, (159851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 16, 12, 17, 98, 23, 85], ⟨169, true, (114501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [80, 1, 98, 101, 100, 27, 26], ⟨567, true, (1734/15625)⟩⟩]
def state56 : List Endpoint := [⟨567, true, (1734/15625)⟩, ⟨169, true, (114501/1000000)⟩, ⟨468, true, (159851/1000000)⟩, ⟨13, true, (219329/500000)⟩, ⟨158, true, (528371/1000000)⟩, ⟨145, true, (90199/250000)⟩, ⟨135, true, (9609/15625)⟩, ⟨258, true, (48329/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨567, true, (1734/15625)⟩, ⟨169, true, (114501/1000000)⟩, ⟨468, true, (159851/1000000)⟩, ⟨13, true, (219329/500000)⟩, ⟨158, true, (528371/1000000)⟩, ⟨145, true, (90199/250000)⟩, ⟨135, true, (9609/15625)⟩, ⟨258, true, (48329/100000)⟩, ⟨125, true, (20349/40000)⟩, ⟨124, true, (143801/250000)⟩, ⟨123, true, (417367/1000000)⟩, ⟨58, true, (590229/1000000)⟩, ⟨379, true, (229977/1000000)⟩, ⟨257, true, (767/6250)⟩, ⟨56, true, (11013/50000)⟩, ⟨126, true, (190361/1000000)⟩, ⟨147, true, (19049/125000)⟩, ⟨356, true, (217999/1000000)⟩, ⟨168, true, (42571/250000)⟩, ⟨148, true, (260079/1000000)⟩, ⟨146, true, (291843/1000000)⟩, ⟨189, true, (162803/1000000)⟩, ⟨139, true, (6933/40000)⟩, ⟨358, true, (140011/1000000)⟩, ⟨138, true, (45731/250000)⟩, ⟨156, true, (4269/10000)⟩, ⟨245, true, (89021/200000)⟩, ⟨15, true, (219329/500000)⟩, ⟨17, true, (126329/500000)⟩, ⟨16, true, (205327/1000000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨235, false, (696031/1000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨35, false, (411413/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 30, 31, 33, 37, 41, 47, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [42, 49, 28, 62, 66, 6], ⟨357, true, (181297/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [43, 50, 29, 63, 4, 35], ⟨137, false, (250819/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [44, 51, 30, 64, 66, 7], ⟨457, true, (2887/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [45, 52, 31, 65, 14, 7], ⟨578, true, (86187/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [45, 22, 64, 33, 74, 14, 63], ⟨236, true, (8383/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [44, 22, 62, 0, 73, 8, 32], ⟨16, true, (102897/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [44, 58, 21, 1, 32, 61, 11], ⟨456, true, (259333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 59, 22, 2, 14, 30, 11], ⟨568, true, (279327/1000000)⟩⟩]
def state57 : List Endpoint := [⟨568, true, (279327/1000000)⟩, ⟨456, true, (259333/1000000)⟩, ⟨16, true, (102897/500000)⟩, ⟨236, true, (8383/62500)⟩, ⟨578, true, (86187/500000)⟩, ⟨457, true, (2887/25000)⟩, ⟨137, false, (250819/500000)⟩, ⟨357, true, (181297/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 28, 23, 66, 67, 61, 32], ⟨368, true, (25739/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 56, 21, 8, 12, 36, 70], ⟨17, true, (126697/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [41, 57, 60, 7, 19, 18, 66], ⟨127, true, (146859/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [42, 58, 61, 8, 65, 17, 33], ⟨137, true, (683/2000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [43, 59, 62, 9, 32, 37, 13], ⟨167, true, (8959/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [44, 60, 63, 10, 32, 17, 34], ⟨178, true, (33283/125000)⟩⟩, ⟨.polynomial 45, [77, 74, 16], ⟨48, true, (345851/1000000)⟩⟩, ⟨.polynomial 0, [77, 5, 64], ⟨15, true, (219697/500000)⟩⟩]
def state58 : List Endpoint := [⟨15, true, (219697/500000)⟩, ⟨48, true, (345851/1000000)⟩, ⟨178, true, (33283/125000)⟩, ⟨167, true, (8959/40000)⟩, ⟨137, true, (683/2000)⟩, ⟨127, true, (146859/500000)⟩, ⟨17, true, (126697/500000)⟩, ⟨368, true, (25739/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 67, [30, 76, 8], ⟨58, true, (592587/1000000)⟩⟩, ⟨.polynomial 47, [12, 32, 69], ⟨123, true, (417489/1000000)⟩⟩, ⟨.polynomial 1, [76, 75, 11], ⟨245, true, (445333/1000000)⟩⟩, ⟨.polynomial 2, [32, 8, 68], ⟨125, true, (254719/500000)⟩⟩, ⟨.polynomial 48, [19, 8, 69], ⟨135, true, (615797/1000000)⟩⟩, ⟨.polynomial 49, [18, 37, 70], ⟨145, true, (45109/125000)⟩⟩, ⟨.polynomial 50, [71, 22, 9], ⟨156, true, (427951/1000000)⟩⟩, ⟨.polynomial 51, [72, 19, 9], ⟨158, true, (265819/500000)⟩⟩]
def state59 : List Endpoint := [⟨158, true, (265819/500000)⟩, ⟨156, true, (427951/1000000)⟩, ⟨145, true, (45109/125000)⟩, ⟨135, true, (615797/1000000)⟩, ⟨125, true, (254719/500000)⟩, ⟨245, true, (445333/1000000)⟩, ⟨123, true, (417489/1000000)⟩, ⟨58, true, (592587/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨158, true, (265819/500000)⟩, ⟨156, true, (427951/1000000)⟩, ⟨145, true, (45109/125000)⟩, ⟨135, true, (615797/1000000)⟩, ⟨125, true, (254719/500000)⟩, ⟨245, true, (445333/1000000)⟩, ⟨123, true, (417489/1000000)⟩, ⟨58, true, (592587/1000000)⟩, ⟨15, true, (219697/500000)⟩, ⟨48, true, (345851/1000000)⟩, ⟨137, true, (683/2000)⟩, ⟨127, true, (146859/500000)⟩, ⟨17, true, (126697/500000)⟩, ⟨368, true, (25739/250000)⟩, ⟨456, true, (259333/1000000)⟩, ⟨16, true, (102897/500000)⟩, ⟨236, true, (8383/62500)⟩, ⟨137, false, (250819/500000)⟩, ⟨13, true, (219329/500000)⟩, ⟨124, true, (143801/250000)⟩, ⟨257, true, (767/6250)⟩, ⟨56, true, (11013/50000)⟩, ⟨147, true, (19049/125000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨359, false, (696031/1000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨128, false, (159981471961/200000000000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨124, false, (167994003037/200000000000)⟩, ⟨123, false, (301525501417/500000000000)⟩, ⟨234, false, (457888865567/1000000000000)⟩, ⟨18, false, (366731/500000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨48, false, (104981/200000)⟩, ⟨14, false, (366731/500000)⟩, ⟨35, false, (411413/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨38, true, (3506609/31250000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 19, 22, 27, 33, 37, 38, 40, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 7, [6, 45, 51, 46, 32], ⟨138, true, (91551/500000)⟩⟩, ⟨.polynomial 9, [59, 42, 55, 4, 35], ⟨357, true, (181423/1000000)⟩⟩, ⟨.polynomial 53, [58, 43, 56, 4, 36], ⟨457, true, (115491/1000000)⟩⟩, ⟨.polynomial 11, [57, 3, 10, 44, 37], ⟨578, true, (4331/25000)⟩⟩, ⟨.polynomial 12, [22, 6, 12, 50, 31], ⟨14, true, (90171/200000)⟩⟩, ⟨.polynomial 54, [23, 43, 58, 15, 28], ⟨139, true, (86889/500000)⟩⟩, ⟨.polynomial 16, [52, 7, 50, 8, 33], ⟨146, true, (146263/500000)⟩⟩, ⟨.polynomial 56, [53, 45, 1, 29, 24], ⟨149, true, (5701/40000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (5701/40000)⟩, ⟨146, true, (146263/500000)⟩, ⟨139, true, (86889/500000)⟩, ⟨14, true, (90171/200000)⟩, ⟨578, true, (4331/25000)⟩, ⟨457, true, (115491/1000000)⟩, ⟨357, true, (181423/1000000)⟩, ⟨138, true, (91551/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [52, 15, 21, 16, 7, 29, 45], ⟨168, true, (17097/100000)⟩⟩, ⟨.polynomial 70, [15, 61, 8, 68, 60, 24, 37], ⟨36, true, (93753/1000000)⟩⟩, ⟨.polynomial 20, [13, 62, 11, 67, 54, 17, 43], ⟨356, true, (218689/1000000)⟩⟩, ⟨.polynomial 59, [49, 16, 53, 15, 3, 31, 40], ⟨147, true, (1527/10000)⟩⟩, ⟨.polynomial 60, [15, 71, 20, 28, 30, 61, 49], ⟨126, true, (38161/200000)⟩⟩, ⟨.polynomial 62, [74, 14, 8, 62, 73, 27, 43], ⟨56, true, (27597/125000)⟩⟩, ⟨.polynomial 29, [75, 55, 33, 68, 74, 11, 50], ⟨257, true, (122953/1000000)⟩⟩, ⟨.polynomial 32, [62, 53, 18, 57, 61, 54, 40], ⟨379, true, (57541/250000)⟩⟩]
def state61 : List Endpoint := [⟨379, true, (57541/250000)⟩, ⟨257, true, (122953/1000000)⟩, ⟨56, true, (27597/125000)⟩, ⟨126, true, (38161/200000)⟩, ⟨147, true, (1527/10000)⟩, ⟨356, true, (218689/1000000)⟩, ⟨36, true, (93753/1000000)⟩, ⟨168, true, (17097/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 63, [32, 3, 60], ⟨123, true, (417933/1000000)⟩⟩, ⟨.polynomial 69, [67, 4, 10], ⟨124, true, (576331/1000000)⟩⟩, ⟨.polynomial 37, [3, 29, 59], ⟨125, true, (509671/1000000)⟩⟩, ⟨.polynomial 65, [17, 29, 60], ⟨135, true, (615923/1000000)⟩⟩, ⟨.polynomial 38, [17, 8, 61], ⟨145, true, (361191/1000000)⟩⟩, ⟨.polynomial 42, [29], ⟨13, true, (219697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 11, 8, 12, 31, 67, 65], ⟨468, true, (80101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 12, 9, 13, 76, 17, 63], ⟨169, true, (114673/1000000)⟩⟩]
def state62 : List Endpoint := [⟨169, true, (114673/1000000)⟩, ⟨468, true, (80101/500000)⟩, ⟨13, true, (219697/500000)⟩, ⟨145, true, (361191/1000000)⟩, ⟨135, true, (615923/1000000)⟩, ⟨125, true, (509671/1000000)⟩, ⟨124, true, (576331/1000000)⟩, ⟨123, true, (417933/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [59, 1, 76, 79, 78, 21, 20], ⟨567, true, (111201/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [59, 66, 37, 79, 83, 5], ⟨357, true, (90721/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [60, 67, 38, 80, 4, 53], ⟨137, false, (20061/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [61, 68, 39, 81, 83, 6], ⟨457, true, (115541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 19, 80, 43, 90, 11, 79], ⟨236, true, (671/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [60, 73, 16, 0, 34, 76, 8], ⟨456, true, (129739/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [56, 69, 14, 4, 8, 38, 83], ⟨17, true, (253829/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [55, 70, 73, 3, 13, 12, 79], ⟨127, true, (294181/1000000)⟩⟩]
def state63 : List Endpoint := [⟨127, true, (294181/1000000)⟩, ⟨17, true, (253829/1000000)⟩, ⟨456, true, (129739/500000)⟩, ⟨236, true, (671/5000)⟩, ⟨457, true, (115541/1000000)⟩, ⟨137, false, (20061/40000)⟩, ⟨357, true, (90721/500000)⟩, ⟨567, true, (111201/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨127, true, (294181/1000000)⟩, ⟨17, true, (253829/1000000)⟩, ⟨456, true, (129739/500000)⟩, ⟨236, true, (671/5000)⟩, ⟨457, true, (115541/1000000)⟩, ⟨137, false, (20061/40000)⟩, ⟨357, true, (90721/500000)⟩, ⟨567, true, (111201/1000000)⟩, ⟨169, true, (114673/1000000)⟩, ⟨468, true, (80101/500000)⟩, ⟨13, true, (219697/500000)⟩, ⟨135, true, (615923/1000000)⟩, ⟨124, true, (576331/1000000)⟩, ⟨379, true, (57541/250000)⟩, ⟨257, true, (122953/1000000)⟩, ⟨147, true, (1527/10000)⟩, ⟨146, true, (146263/500000)⟩, ⟨139, true, (86889/500000)⟩, ⟨156, true, (427951/1000000)⟩, ⟨17, false, (52189/125000)⟩, ⟨459, false, (41604315101/100000000000)⟩, ⟨145, false, (10319580289/20000000000)⟩, ⟨135, false, (411413/500000)⟩, ⟨259, false, (696031/1000000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨14, false, (366731/500000)⟩, ⟨35, false, (411413/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (9680419711/20000000000)⟩, ⟨345, true, (88587/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (97149594287/250000000000)⟩, ⟨35, true, (56152776759/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 20, 25, 26, 33, 55, 56, 57, 59, 61, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [20, 28, 31, 4, 34, 11, 17], ⟨137, true, (170981/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [21, 29, 32, 5, 17, 19, 9], ⟨167, true, (224457/1000000)⟩⟩, ⟨.polynomial 45, [44, 41, 11], ⟨48, true, (173101/500000)⟩⟩, ⟨.polynomial 0, [44, 4, 33], ⟨15, true, (439829/1000000)⟩⟩, ⟨.polynomial 1, [41, 40, 6], ⟨245, true, (222739/500000)⟩⟩, ⟨.polynomial 2, [19, 5, 35], ⟨125, true, (255067/500000)⟩⟩, ⟨.polynomial 48, [12, 5, 36], ⟨135, true, (154101/250000)⟩⟩, ⟨.polynomial 49, [11, 22, 37], ⟨145, true, (361241/1000000)⟩⟩]
def state64 : List Endpoint := [⟨145, true, (361241/1000000)⟩, ⟨135, true, (154101/250000)⟩, ⟨125, true, (255067/500000)⟩, ⟨245, true, (222739/500000)⟩, ⟨15, true, (439829/1000000)⟩, ⟨48, true, (173101/500000)⟩, ⟨167, true, (224457/1000000)⟩, ⟨137, true, (170981/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 50, [38, 15, 6], ⟨156, true, (214329/500000)⟩⟩, ⟨.polynomial 9, [53, 39, 50, 2, 33], ⟨357, true, (181517/1000000)⟩⟩, ⟨.polynomial 53, [53, 40, 51, 2, 34], ⟨457, true, (28887/250000)⟩⟩, ⟨.polynomial 54, [21, 38, 51, 10, 30], ⟨139, true, (34809/200000)⟩⟩, ⟨.polynomial 16, [46, 3, 44, 4, 34], ⟨146, true, (36623/125000)⟩⟩, ⟨.polynomial 56, [47, 40, 1, 28, 18], ⟨149, true, (28549/200000)⟩⟩, ⟨.polynomial 59, [41, 9, 45, 8, 0, 28, 37], ⟨147, true, (152899/1000000)⟩⟩, ⟨.polynomial 60, [8, 60, 11, 18, 25, 51, 41], ⟨126, true, (95533/500000)⟩⟩]
def state65 : List Endpoint := [⟨126, true, (95533/500000)⟩, ⟨147, true, (152899/1000000)⟩, ⟨149, true, (28549/200000)⟩, ⟨146, true, (36623/125000)⟩, ⟨139, true, (34809/200000)⟩, ⟨457, true, (28887/250000)⟩, ⟨357, true, (181517/1000000)⟩, ⟨156, true, (214329/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 29, [63, 46, 28, 57, 62, 5, 41], ⟨257, true, (123103/1000000)⟩⟩, ⟨.polynomial 71, [61, 44, 13, 30, 27, 45, 39], ⟨79, true, (236159/1000000)⟩⟩, ⟨.polynomial 72, [13, 45, 12, 49, 30, 46, 39], ⟨279, true, (276117/1000000)⟩⟩, ⟨.polynomial 32, [54, 46, 12, 50, 53, 47, 40], ⟨379, true, (115137/500000)⟩⟩, ⟨.polynomial 73, [11, 51, 7, 48, 22, 47, 41], ⟨679, true, (44209/250000)⟩⟩, ⟨.polynomial 74, [62, 3, 49], ⟨59, true, (422159/1000000)⟩⟩, ⟨.polynomial 63, [25, 6, 54], ⟨123, true, (209133/500000)⟩⟩, ⟨.polynomial 75, [6, 4, 51], ⟨259, true, (24611/50000)⟩⟩]
def state66 : List Endpoint := [⟨259, true, (24611/50000)⟩, ⟨123, true, (209133/500000)⟩, ⟨59, true, (422159/1000000)⟩, ⟨679, true, (44209/250000)⟩, ⟨379, true, (115137/500000)⟩, ⟨279, true, (276117/1000000)⟩, ⟨79, true, (236159/1000000)⟩, ⟨257, true, (123103/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨259, true, (24611/50000)⟩, ⟨123, true, (209133/500000)⟩, ⟨59, true, (422159/1000000)⟩, ⟨679, true, (44209/250000)⟩, ⟨379, true, (115137/500000)⟩, ⟨279, true, (276117/1000000)⟩, ⟨126, true, (95533/500000)⟩, ⟨147, true, (152899/1000000)⟩, ⟨457, true, (28887/250000)⟩, ⟨357, true, (181517/1000000)⟩, ⟨15, true, (439829/1000000)⟩, ⟨48, true, (173101/500000)⟩, ⟨17, true, (253829/1000000)⟩, ⟨567, true, (111201/1000000)⟩, ⟨15, false, (150877900903/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 8, 9, 13, 14, 20, 21, 25, 31, 48, 51, 52, 53, 54, 55, 56, 57, 60, 62, 63, 64, 65, 66, 69, 70, 72] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 76, [9, 4, 16], ⟨359, true, (504791/1000000)⟩⟩, ⟨.polynomial 38, [9, 8, 19], ⟨145, true, (361447/1000000)⟩⟩, ⟨.polynomial 77, [10, 21, 18], ⟨459, true, (75387/250000)⟩⟩, ⟨.polynomial 78, [16, 19, 6], ⟨569, true, (381037/1000000)⟩⟩, ⟨.polynomial 42, [14], ⟨13, true, (439829/1000000)⟩⟩, ⟨.polynomial 43, [3], ⟨134, false, (638553/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [20, 24, 18, 32, 34, 28, 12], ⟨267, true, (108111/1000000)⟩⟩]
def state67 : List Endpoint := [⟨267, true, (108111/1000000)⟩, ⟨134, false, (638553/1000000)⟩, ⟨13, true, (439829/1000000)⟩, ⟨569, true, (381037/1000000)⟩, ⟨459, true, (75387/250000)⟩, ⟨145, true, (361447/1000000)⟩, ⟨359, true, (504791/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-439829/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-173101/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-422159/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-209133/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-24611/50000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((638553/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-504791/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((174613/250000),[]), (1,[3, 12])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-276117/1000000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-108111/1000000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-115137/500000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-381037/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (439829/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((439829/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (173101/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((173101/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (422159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((422159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (209133/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((209133/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (24611/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((24611/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (638553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((638553/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (504791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((504791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (75387/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((75387/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (276117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((276117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (108111/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((108111/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (115137/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((115137/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨569, true, (381037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((381037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((138471/1000000),(312649/1000000)), ((130951/1000000),(60997/200000)), ((635191/1000000),(392497/500000)), ((482791/1000000),(71377/125000)), ((635191/1000000),(392497/500000)), ((343717/500000),(53041/62500)), ((84677/250000),(237177/500000)), ((115639/500000),(176313/500000)), ((449313/1000000),(542203/1000000)), ((795901/1000000),(41889/50000)), ((863719/1000000),1), ((138471/1000000),(12873/50000)), ((130951/1000000),(115669/500000)), ((875687/1000000),(59713/62500))]

def box0 : Box := [((66807/500000),(8297/25000)), ((12691/100000),(46433/125000)), ((600203/1000000),(411413/500000)), ((239577/500000),(657857/1000000)), ((614059/1000000),(411413/500000)), ((167037/250000),(433207/500000)), ((78869/250000),(504991/1000000)), ((7059/31250),(424907/1000000)), ((8749/25000),(591267/1000000)), ((89443/125000),(432911/500000)), ((211/250),1), ((16619/125000),(62331/200000)), ((25359/200000),(192297/500000)), ((780661/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(66807/500000)⟩, ⟨1,1,true,(12691/100000)⟩, ⟨2,0,false,(8297/25000)⟩, ⟨2,2,true,(600203/1000000)⟩, ⟨2,5,true,(167037/250000)⟩, ⟨3,3,true,(239577/500000)⟩, ⟨3,11,false,(62331/200000)⟩, ⟨4,4,true,(614059/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((66807/500000),(8297/25000)), ((12691/100000),(340071/1000000)), ((121933/200000),(411297/500000)), ((239577/500000),(657857/1000000)), ((61913/100000),(411413/500000)), ((167037/250000),(433207/500000)), ((78869/250000),(504991/1000000)), ((7059/31250),(424907/1000000)), ((8749/25000),(591267/1000000)), ((89443/125000),(432911/500000)), ((211/250),1), ((33409/250000),(62331/200000)), ((12691/100000),(165303/500000)), ((780661/1000000),1)]
def cutGroup1 : List Cut := [⟨4,12,false,(167781/500000)⟩, ⟨5,12,true,(12691/100000)⟩, ⟨6,11,true,(33409/250000)⟩, ⟨7,1,false,(340071/1000000)⟩, ⟨7,2,true,(121933/200000)⟩, ⟨8,4,true,(61913/100000)⟩, ⟨8,12,false,(165303/500000)⟩, ⟨9,2,false,(411297/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((66807/500000),(8297/25000)), ((12691/100000),(340071/1000000)), ((121933/200000),(411297/500000)), ((239577/500000),(622531/1000000)), ((61913/100000),(411413/500000)), ((167037/250000),(216591/250000)), ((78869/250000),(250387/500000)), ((7059/31250),(84209/200000)), ((8749/25000),(591267/1000000)), ((89443/125000),(432911/500000)), ((211/250),1), ((33409/250000),(62331/200000)), ((12691/100000),(63607/200000)), ((83561/100000),1)]
def cutGroup2 : List Cut := [⟨10,3,false,(632171/1000000)⟩, ⟨11,12,false,(63607/200000)⟩, ⟨12,3,false,(622531/1000000)⟩, ⟨13,5,false,(216591/250000)⟩, ⟨13,13,true,(208089/250000)⟩, ⟨14,6,false,(250387/500000)⟩, ⟨14,7,false,(84209/200000)⟩, ⟨15,13,true,(83561/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((66807/500000),(8297/25000)), ((12691/100000),(340071/1000000)), ((121933/200000),(411297/500000)), ((239577/500000),(622531/1000000)), ((61913/100000),(411413/500000)), ((167037/250000),(216591/250000)), ((331457/1000000),(250387/500000)), ((226621/1000000),(384431/1000000)), ((403027/1000000),(22897/40000)), ((89443/125000),(106171/125000)), ((211/250),1), ((33409/250000),(62331/200000)), ((12691/100000),(152683/500000)), ((83561/100000),1)]
def cutGroup3 : List Cut := [⟨16,9,false,(106171/125000)⟩, ⟨17,8,true,(403027/1000000)⟩, ⟨18,6,true,(163813/500000)⟩, ⟨19,8,false,(22897/40000)⟩, ⟨20,7,false,(384431/1000000)⟩, ⟨21,7,true,(226621/1000000)⟩, ⟨22,6,true,(331457/1000000)⟩, ⟨23,12,false,(152683/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((133681/1000000),(8297/25000)), ((12691/100000),(340071/1000000)), ((61913/100000),(404879/500000)), ((239577/500000),(622531/1000000)), ((61913/100000),(404879/500000)), ((167037/250000),(431903/500000)), ((331457/1000000),(250387/500000)), ((226621/1000000),(384431/1000000)), ((403027/1000000),(22897/40000)), ((380119/500000),(106171/125000)), ((211/250),1), ((133681/1000000),(62331/200000)), ((12691/100000),(152683/500000)), ((83561/100000),1)]
def cutGroup4 : List Cut := [⟨24,9,true,(380119/500000)⟩, ⟨25,2,true,(61913/100000)⟩, ⟨25,4,false,(411297/500000)⟩, ⟨26,0,true,(133681/1000000)⟩, ⟨27,11,true,(133681/1000000)⟩, ⟨28,2,false,(404879/500000)⟩, ⟨29,4,false,(404879/500000)⟩, ⟨30,5,false,(431903/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((136287/1000000),(64129/200000)), ((127831/1000000),(340071/1000000)), ((61913/100000),(404879/500000)), ((479883/1000000),(622531/1000000)), ((61913/100000),(404879/500000)), ((84931/125000),(431903/500000)), ((331457/1000000),(250387/500000)), ((226621/1000000),(384431/1000000)), ((403027/1000000),(22897/40000)), ((380119/500000),(106171/125000)), ((211/250),1), ((133681/1000000),(276329/1000000)), ((1019/8000),(152683/500000)), ((83561/100000),1)]
def cutGroup5 : List Cut := [⟨31,12,true,(1019/8000)⟩, ⟨32,1,true,(1019/8000)⟩, ⟨0,0,true,(136287/1000000)⟩, ⟨1,1,true,(127831/1000000)⟩, ⟨2,0,false,(64129/200000)⟩, ⟨2,5,true,(84931/125000)⟩, ⟨3,3,true,(479883/1000000)⟩, ⟨3,11,false,(276329/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((136287/1000000),(64129/200000)), ((127831/1000000),(162773/500000)), ((61913/100000),(808703/1000000)), ((479883/1000000),(301831/500000)), ((620051/1000000),(404879/500000)), ((84931/125000),(431903/500000)), ((331457/1000000),(250387/500000)), ((226621/1000000),(384431/1000000)), ((403027/1000000),(22897/40000)), ((380119/500000),(106171/125000)), ((851957/1000000),1), ((68189/500000),(276329/1000000)), ((127831/1000000),(304967/1000000)), ((83561/100000),1)]
def cutGroup6 : List Cut := [⟨5,12,true,(127831/1000000)⟩, ⟨6,11,true,(68189/500000)⟩, ⟨7,1,false,(162773/500000)⟩, ⟨8,4,true,(620051/1000000)⟩, ⟨9,2,false,(808703/1000000)⟩, ⟨9,10,true,(851957/1000000)⟩, ⟨11,12,false,(304967/1000000)⟩, ⟨12,3,false,(301831/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((136287/1000000),(64129/200000)), ((127831/1000000),(162773/500000)), ((61913/100000),(808703/1000000)), ((479883/1000000),(301831/500000)), ((310261/500000),(404879/500000)), ((84931/125000),(431811/500000)), ((331457/1000000),(61101/125000)), ((226621/1000000),(384431/1000000)), ((100987/250000),(22897/40000)), ((380119/500000),(42259/50000)), ((851957/1000000),1), ((68189/500000),(276329/1000000)), ((127831/1000000),(145059/500000)), ((214989/250000),1)]
def cutGroup7 : List Cut := [⟨12,12,false,(145059/500000)⟩, ⟨13,5,false,(431811/500000)⟩, ⟨13,13,true,(8449/10000)⟩, ⟨33,4,true,(310261/500000)⟩, ⟨14,6,false,(61101/125000)⟩, ⟨15,13,true,(214989/250000)⟩, ⟨16,9,false,(42259/50000)⟩, ⟨17,8,true,(100987/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((136287/1000000),(64129/200000)), ((127831/1000000),(162773/500000)), ((61913/100000),(808703/1000000)), ((479883/1000000),(301831/500000)), ((623359/1000000),(404879/500000)), ((84931/125000),(431811/500000)), ((334463/1000000),(61101/125000)), ((229317/1000000),(182993/500000)), ((406427/1000000),(111387/200000)), ((380119/500000),(42259/50000)), ((851957/1000000),1), ((68189/500000),(276329/1000000)), ((127831/1000000),(283393/1000000)), ((214989/250000),1)]
def cutGroup8 : List Cut := [⟨19,4,true,(623359/1000000)⟩, ⟨19,8,false,(111387/200000)⟩, ⟨20,7,false,(182993/500000)⟩, ⟨21,7,true,(229317/1000000)⟩, ⟨22,6,true,(334463/1000000)⟩, ⟨23,8,true,(202023/500000)⟩, ⟨23,12,false,(283393/1000000)⟩, ⟨24,8,true,(406427/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((136589/1000000),(64129/200000)), ((127831/1000000),(162773/500000)), ((623359/1000000),(100111/125000)), ((479883/1000000),(301831/500000)), ((623359/1000000),(100111/125000)), ((84931/125000),(431811/500000)), ((334463/1000000),(61101/125000)), ((229317/1000000),(182993/500000)), ((406427/1000000),(111387/200000)), ((97449/125000),(42259/50000)), ((851957/1000000),1), ((136589/1000000),(276329/1000000)), ((127831/1000000),(283393/1000000)), ((214989/250000),(197813/200000))]
def cutGroup9 : List Cut := [⟨24,9,true,(97449/125000)⟩, ⟨24,13,false,(197813/200000)⟩, ⟨25,2,true,(623359/1000000)⟩, ⟨25,4,false,(808703/1000000)⟩, ⟨26,0,true,(136589/1000000)⟩, ⟨27,11,true,(136589/1000000)⟩, ⟨28,2,false,(100111/125000)⟩, ⟨29,4,false,(100111/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((69129/500000),(312649/1000000)), ((128529/1000000),(162773/500000)), ((623359/1000000),(100111/125000)), ((482791/1000000),(301831/500000)), ((623359/1000000),(100111/125000)), ((343717/500000),(34473/40000)), ((334463/1000000),(61101/125000)), ((229317/1000000),(182993/500000)), ((406427/1000000),(111387/200000)), ((97449/125000),(42259/50000)), ((851957/1000000),1), ((136589/1000000),(276329/1000000)), ((64117/500000),(283393/1000000)), ((214989/250000),(197813/200000))]
def cutGroup10 : List Cut := [⟨30,5,false,(34473/40000)⟩, ⟨31,12,true,(64117/500000)⟩, ⟨32,1,true,(64117/500000)⟩, ⟨0,0,true,(69129/500000)⟩, ⟨1,1,true,(128529/1000000)⟩, ⟨2,0,false,(312649/1000000)⟩, ⟨2,5,true,(343717/500000)⟩, ⟨3,3,true,(482791/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((69129/500000),(312649/1000000)), ((128529/1000000),(315563/1000000)), ((623359/1000000),(200037/250000)), ((482791/1000000),(592981/1000000)), ((156517/250000),(100111/125000)), ((343717/500000),(34473/40000)), ((334463/1000000),(61101/125000)), ((229317/1000000),(182993/500000)), ((406427/1000000),(111387/200000)), ((97449/125000),(42259/50000)), ((863719/1000000),1), ((69159/500000),(12873/50000)), ((128529/1000000),(283393/1000000)), ((214989/250000),(197813/200000))]
def cutGroup11 : List Cut := [⟨3,11,false,(12873/50000)⟩, ⟨4,4,true,(156517/250000)⟩, ⟨5,12,true,(128529/1000000)⟩, ⟨6,11,true,(69159/500000)⟩, ⟨7,1,false,(315563/1000000)⟩, ⟨9,2,false,(200037/250000)⟩, ⟨9,10,true,(863719/1000000)⟩, ⟨12,3,false,(592981/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((69129/500000),(312649/1000000)), ((128529/1000000),(315563/1000000)), ((623359/1000000),(200037/250000)), ((482791/1000000),(592981/1000000)), ((635191/1000000),(100111/125000)), ((343717/500000),(53041/62500)), ((334463/1000000),(237177/500000)), ((229317/1000000),(182993/500000)), ((203849/500000),(542203/1000000)), ((97449/125000),(41889/50000)), ((863719/1000000),1), ((69159/500000),(12873/50000)), ((128529/1000000),(67943/250000)), ((875687/1000000),(197813/200000))]
def cutGroup12 : List Cut := [⟨12,12,false,(67943/250000)⟩, ⟨13,5,false,(53041/62500)⟩, ⟨14,6,false,(237177/500000)⟩, ⟨15,13,true,(875687/1000000)⟩, ⟨16,9,false,(41889/50000)⟩, ⟨17,8,true,(203849/500000)⟩, ⟨19,4,true,(635191/1000000)⟩, ⟨19,8,false,(542203/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((69129/500000),(312649/1000000)), ((128529/1000000),(60997/200000)), ((623359/1000000),(200037/250000)), ((482791/1000000),(71377/125000)), ((635191/1000000),(100111/125000)), ((343717/500000),(53041/62500)), ((84677/250000),(237177/500000)), ((115639/500000),(176313/500000)), ((449313/1000000),(542203/1000000)), ((97449/125000),(41889/50000)), ((863719/1000000),1), ((69159/500000),(12873/50000)), ((128529/1000000),(263669/1000000)), ((875687/1000000),(197813/200000))]
def cutGroup13 : List Cut := [⟨20,7,false,(176313/500000)⟩, ⟨21,7,true,(115639/500000)⟩, ⟨22,1,false,(60997/200000)⟩, ⟨22,6,true,(84677/250000)⟩, ⟨23,8,true,(412913/1000000)⟩, ⟨23,12,false,(263669/1000000)⟩, ⟨24,3,false,(71377/125000)⟩, ⟨24,8,true,(449313/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((138471/1000000),(312649/1000000)), ((128529/1000000),(60997/200000)), ((635191/1000000),(392497/500000)), ((482791/1000000),(71377/125000)), ((635191/1000000),(200037/250000)), ((343717/500000),(53041/62500)), ((84677/250000),(237177/500000)), ((115639/500000),(176313/500000)), ((449313/1000000),(542203/1000000)), ((795901/1000000),(41889/50000)), ((863719/1000000),1), ((138471/1000000),(12873/50000)), ((128529/1000000),(115669/500000)), ((875687/1000000),(59713/62500))]
def cutGroup14 : List Cut := [⟨24,9,true,(795901/1000000)⟩, ⟨24,12,false,(115669/500000)⟩, ⟨24,13,false,(59713/62500)⟩, ⟨25,2,true,(635191/1000000)⟩, ⟨25,4,false,(200037/250000)⟩, ⟨26,0,true,(138471/1000000)⟩, ⟨27,11,true,(138471/1000000)⟩, ⟨28,2,false,(392497/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨29,4,false,(392497/500000)⟩, ⟨31,12,true,(130951/1000000)⟩, ⟨32,1,true,(130951/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  exact coordinate_bounds p hbox hs hstate67


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-447434581269/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-343164637499/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-90728637839/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-88438213869/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-8218596101/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-417707860027/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((124085997/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-323076894959/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-20265145281/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-191811401527/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((36965264221/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-118867387189/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-153288550023/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-66842747863/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1326489021/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-575544721/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-53219262087/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-162650221/1250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    apply Bracket.fact_intro (7,8,9) false
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((-14764122833/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (7,8,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (4721640421/8000000000)⟩, ⟨158, false, (371749330611/500000000000)⟩, ⟨156, false, (139107164377/250000000000)⟩, ⟨459, false, (73000993373/200000000000)⟩, ⟨145, false, (236604763571/500000000000)⟩, ⟨379, false, (85253451111/250000000000)⟩, ⟨359, false, (654043/1000000)⟩, ⟨135, false, (392497/500000)⟩, ⟨279, false, (6139272669/15625000000)⟩, ⟨259, false, (39539902417/62500000000)⟩, ⟨247, false, (287184781439/500000000000)⟩, ⟨124, false, (20307469109/25000000000)⟩, ⟨245, false, (7820080827/12500000000)⟩, ⟨123, false, (34691094763/62500000000)⟩, ⟨234, false, (46683627211/125000000000)⟩, ⟨18, false, (142037/200000)⟩, ⟨59, false, (528472559299/1000000000000)⟩, ⟨58, false, (861529/1000000)⟩, ⟨56, false, (97480860757/250000000000)⟩, ⟨15, false, (55749096389/100000000000)⟩, ⟨48, false, (86509/200000)⟩, ⟨47, false, (1701879837/3125000000)⟩, ⟨14, false, (142037/200000)⟩, ⟨45, false, (2008812609/3125000000)⟩, ⟨13, false, (55749096389/100000000000)⟩, ⟨35, false, (392497/500000)⟩, ⟨34, false, (257732772399/500000000000)⟩, ⟨23, false, (204485889907/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (9358611377/50000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (126560266693/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (24767420043/250000000000)⟩, ⟨456, true, (68112221001/250000000000)⟩, ⟨145, true, (8192460731/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (635191/1000000)⟩, ⟨349, true, (227789046509/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (288340800087/1000000000000)⟩, ⟨346, true, (162022951969/1000000000000)⟩, ⟨134, true, (263395236429/500000000000)⟩, ⟨345, true, (107503/500000)⟩, ⟨129, true, (114672088337/1000000000000)⟩, ⟨127, true, (323076894959/1000000000000)⟩, ⟨126, true, (23429664403/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (322085854541/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (125004190929/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (493533673061/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (157183418617/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (251633947477/500000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (242267227601/500000000000)⟩, ⟨39, true, (398578369457/1000000000000)⟩, ⟨38, true, (119600033649/1000000000000)⟩, ⟨35, true, (635191/1000000)⟩, ⟨34, true, (1116187391/3125000000)⟩, ⟨29, true, (114672088337/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (4721640421/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((4721640421/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (371749330611/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((371749330611/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (139107164377/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((139107164377/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (73000993373/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((73000993373/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (236604763571/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((236604763571/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (85253451111/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((85253451111/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (654043/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((654043/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (392497/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((392497/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (6139272669/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((6139272669/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (39539902417/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((39539902417/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (287184781439/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((287184781439/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (20307469109/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((20307469109/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (7820080827/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((7820080827/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (34691094763/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((34691094763/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (46683627211/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((46683627211/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (142037/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((142037/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (528472559299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((528472559299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (861529/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((861529/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (97480860757/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((97480860757/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (55749096389/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((55749096389/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (86509/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((86509/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,7) true (1701879837/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((1701879837/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (142037/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((142037/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (2008812609/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2008812609/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (55749096389/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((55749096389/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (392497/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((392497/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (257732772399/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((257732772399/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (204485889907/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((204485889907/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,7) true (9358611377/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 7 false
              [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8])] ((-9358611377/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (126560266693/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-126560266693/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (24767420043/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-24767420043/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (68112221001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-68112221001/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (8192460731/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-8192460731/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (635191/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-635191/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (227789046509/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-227789046509/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (288340800087/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-288340800087/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (162022951969/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-162022951969/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (263395236429/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-263395236429/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (107503/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-107503/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,9) false (114672088337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-114672088337/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (323076894959/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-323076894959/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (23429664403/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-23429664403/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (322085854541/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-322085854541/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (125004190929/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-125004190929/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (493533673061/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-493533673061/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (157183418617/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-157183418617/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (251633947477/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-251633947477/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (242267227601/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-242267227601/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (398578369457/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-398578369457/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (119600033649/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-119600033649/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (635191/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-635191/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (1116187391/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1116187391/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (114672088337/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-114672088337/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (1,[36, 48]), (-1,[38, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (1,[48, 69]), (-1,[49, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(-1,[25, 157]), (1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [[(-1,[45, 579]), (-1,[57, 459]), (1,[59, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,4,7,8,9⟩
def clause : Clause := [[(1,[457, 589]), (-1,[458, 579]), (-1,[459, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(1,[135, 168]), (-1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(-1,[347, 579]), (-1,[357, 479]), (1,[379, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,3,1,7⟩
def clause : Clause := [[(-1,[39, 179]), (-1,[19, 379]), (1,[79, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,2,4,1,7⟩
def clause : Clause := [[(-1,[249, 179]), (-1,[129, 479]), (1,[279, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(1,[147, 59]), (-1,[179, 45]), (-1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (-1,[589, 46]), (1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(-1,[15, 479]), (-1,[157, 49]), (1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [[(-1,[125, 479]), (-1,[157, 249]), (1,[127, 459]), (-1,[257, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [[(-1,[135, 479]), (-1,[157, 349]), (1,[137, 459]), (-1,[357, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 9 5 1 7 8
def clause : Clause := [[(-1,[157, 489]), (1,[178, 459]), (-1,[578, 149]), (-1,[158, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (-1,[479, 135]), (1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (-1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,4,1,7,8⟩
def clause : Clause := [[(1,[134, 378]), (-1,[347, 138]), (-1,[348, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,0,5,1,9⟩
def clause : Clause := [[(-1,[45, 149]), (-1,[14, 459]), (1,[49, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (-1,[17, 479]), (1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (-1,[127, 479]), (1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [[(-1,[357, 179]), (1,[137, 579]), (-1,[379, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨9,0,2,1,7⟩
def clause : Clause := [[(-1,[29, 179]), (-1,[19, 279]), (1,[79, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 3 2 1 7 9
def clause : Clause := [[(1,[127, 39]), (-1,[179, 23]), (-1,[279, 13]), (-1,[129, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 3 4 5 7 9
def clause : Clause := [[(-1,[457, 39]), (-1,[579, 34]), (-1,[479, 35]), (1,[459, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 1 4 5 7 9
def clause : Clause := [[(-1,[457, 19]), (-1,[579, 14]), (-1,[479, 15]), (1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 3 0 4 7 8
def clause : Clause := [[(-1,[47, 238]), (1,[478, 23]), (1,[78, 234]), (-1,[48, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 4 0 3 5 1
def clause : Clause := [[(1,[35, 124]), (-1,[135, 24]), (-1,[15, 234]), (-1,[13, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 4 0 5 1 7
def clause : Clause := [[(1,[15, 247]), (-1,[157, 24]), (-1,[17, 245]), (-1,[57, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by simpa [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 66, 60], ⟨468, false, (49309/200000)⟩⟩, ⟨.polynomial 1, [20, 64, 35], ⟨17, false, (371491/1000000)⟩⟩, ⟨.polynomial 2, [18, 65, 32], ⟨79, false, (342473/1000000)⟩⟩, ⟨.polynomial 3, [61, 54, 44], ⟨123, true, (139859/500000)⟩⟩, ⟨.polynomial 4, [59, 57, 42], ⟨245, true, (28653/62500)⟩⟩, ⟨.polynomial 5, [57, 55, 39], ⟨125, true, (127269/250000)⟩⟩, ⟨.polynomial 6, [43, 41, 36], ⟨459, true, (285069/1000000)⟩⟩, ⟨.polynomial 6, [10, 42, 37], ⟨457, false, (35801/200000)⟩⟩]
def state0 : List Endpoint := [⟨457, false, (35801/200000)⟩, ⟨459, true, (285069/1000000)⟩, ⟨125, true, (127269/250000)⟩, ⟨245, true, (28653/62500)⟩, ⟨123, true, (139859/500000)⟩, ⟨79, false, (342473/1000000)⟩, ⟨17, false, (371491/1000000)⟩, ⟨468, false, (49309/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [42, 39, 37], ⟨156, true, (93293/250000)⟩⟩, ⟨.polynomial 8, [80, 69, 78, 75, 29], ⟨36, true, (10251/100000)⟩⟩, ⟨.polynomial 9, [77, 70, 76, 72, 30], ⟨56, true, (239359/1000000)⟩⟩, ⟨.polynomial 10, [77, 70, 75, 71, 31], ⟨69, true, (107159/500000)⟩⟩, ⟨.polynomial 11, [87, 6, 86, 7, 23], ⟨25, true, (227339/1000000)⟩⟩, ⟨.polynomial 12, [69, 66, 68, 7, 25], ⟨126, true, (16859/100000)⟩⟩, ⟨.polynomial 13, [84, 58, 83, 62, 40], ⟨358, true, (164487/1000000)⟩⟩, ⟨.polynomial 14, [11, 59, 72, 62, 29], ⟨138, true, (100417/500000)⟩⟩]
def state1 : List Endpoint := [⟨138, true, (100417/500000)⟩, ⟨358, true, (164487/1000000)⟩, ⟨126, true, (16859/100000)⟩, ⟨25, true, (227339/1000000)⟩, ⟨69, true, (107159/500000)⟩, ⟨56, true, (239359/1000000)⟩, ⟨36, true, (10251/100000)⟩, ⟨156, true, (93293/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [3, 50, 79, 10, 35], ⟨257, true, (122847/1000000)⟩⟩, ⟨.polynomial 16, [87, 51, 80, 59, 36], ⟨357, true, (211923/1000000)⟩⟩, ⟨.polynomial 17, [85, 52, 81, 57, 10], ⟨15, true, (210993/500000)⟩⟩, ⟨.polynomial 18, [86, 49, 82, 12, 11], ⟨59, true, (199919/500000)⟩⟩, ⟨.polynomial 19, [83, 53, 82, 54, 39], ⟨578, true, (37867/200000)⟩⟩, ⟨.polynomial 20, [57, 51, 14, 0, 13], ⟨589, true, (87459/250000)⟩⟩, ⟨.polynomial 21, [69, 13, 63, 61, 29], ⟨146, true, (289249/1000000)⟩⟩, ⟨.polynomial 22, [64, 56, 7, 14, 30], ⟨168, true, (19431/125000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (19431/125000)⟩, ⟨146, true, (289249/1000000)⟩, ⟨589, true, (87459/250000)⟩, ⟨578, true, (37867/200000)⟩, ⟨59, true, (199919/500000)⟩, ⟨15, true, (210993/500000)⟩, ⟨357, true, (211923/1000000)⟩, ⟨257, true, (122847/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [90, 0, 84, 1, 23], ⟨16, true, (33549/200000)⟩⟩, ⟨.polynomial 24, [70, 55, 7, 60, 17], ⟨379, true, (129953/500000)⟩⟩, ⟨.polynomial 24, [71, 56, 8, 61, 31], ⟨457, true, (13643/100000)⟩⟩, ⟨.polynomial 25, [95, 55, 88, 1, 24], ⟨139, true, (89407/500000)⟩⟩, ⟨.polynomial 26, [82, 56, 77, 63, 36], ⟨149, true, (179613/1000000)⟩⟩, ⟨.polynomial 27, [76, 18, 70, 96, 75, 10, 54], ⟨146, true, (305129/1000000)⟩⟩, ⟨.polynomial 28, [71, 92, 70, 11, 14, 19, 55], ⟨168, true, (185719/1000000)⟩⟩, ⟨.polynomial 29, [59, 98, 66, 12, 2, 94, 47], ⟨147, true, (5973/31250)⟩⟩]
def state3 : List Endpoint := [⟨147, true, (5973/31250)⟩, ⟨168, true, (185719/1000000)⟩, ⟨146, true, (305129/1000000)⟩, ⟨149, true, (179613/1000000)⟩, ⟨139, true, (89407/500000)⟩, ⟨457, true, (13643/100000)⟩, ⟨379, true, (129953/500000)⟩, ⟨16, true, (33549/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [68, 20, 10, 98, 25, 92, 50], ⟨489, true, (101273/500000)⟩⟩, ⟨.polynomial 31, [75, 93, 24, 102, 74, 95, 48], ⟨356, true, (228357/1000000)⟩⟩, ⟨.polynomial 32, [27, 107, 14, 89, 98, 87, 57], ⟨269, true, (171899/1000000)⟩⟩, ⟨.polynomial 33, [101, 19, 95, 82, 100, 76, 59], ⟨468, true, (167923/1000000)⟩⟩, ⟨.polynomial 33, [102, 20, 96, 83, 101, 77, 35], ⟨13, true, (379711/1000000)⟩⟩, ⟨.polynomial 34, [26, 21, 97, 79, 99, 78, 61], ⟨568, true, (148537/500000)⟩⟩, ⟨.polynomial 35, [108, 9, 19, 81, 1, 31, 45], ⟨49, true, (528131/1000000)⟩⟩, ⟨.polynomial 36, [20, 74, 73, 0, 102, 10, 42], ⟨17, true, (57569/200000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (57569/200000)⟩, ⟨49, true, (528131/1000000)⟩, ⟨568, true, (148537/500000)⟩, ⟨13, true, (379711/1000000)⟩, ⟨468, true, (167923/1000000)⟩, ⟨269, true, (171899/1000000)⟩, ⟨356, true, (228357/1000000)⟩, ⟨489, true, (101273/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨17, true, (57569/200000)⟩, ⟨568, true, (148537/500000)⟩, ⟨13, true, (379711/1000000)⟩, ⟨468, true, (167923/1000000)⟩, ⟨269, true, (171899/1000000)⟩, ⟨356, true, (228357/1000000)⟩, ⟨489, true, (101273/500000)⟩, ⟨147, true, (5973/31250)⟩, ⟨168, true, (185719/1000000)⟩, ⟨146, true, (305129/1000000)⟩, ⟨149, true, (179613/1000000)⟩, ⟨139, true, (89407/500000)⟩, ⟨457, true, (13643/100000)⟩, ⟨16, true, (33549/200000)⟩, ⟨578, true, (37867/200000)⟩, ⟨15, true, (210993/500000)⟩, ⟨357, true, (211923/1000000)⟩, ⟨257, true, (122847/1000000)⟩, ⟨138, true, (100417/500000)⟩, ⟨358, true, (164487/1000000)⟩, ⟨126, true, (16859/100000)⟩, ⟨56, true, (239359/1000000)⟩, ⟨36, true, (10251/100000)⟩, ⟨457, false, (35801/200000)⟩, ⟨125, true, (127269/250000)⟩, ⟨245, true, (28653/62500)⟩, ⟨17, false, (371491/1000000)⟩, ⟨589, false, (4721640421/8000000000)⟩, ⟨158, false, (371749330611/500000000000)⟩, ⟨156, false, (139107164377/250000000000)⟩, ⟨459, false, (73000993373/200000000000)⟩, ⟨145, false, (236604763571/500000000000)⟩, ⟨359, false, (654043/1000000)⟩, ⟨135, false, (392497/500000)⟩, ⟨259, false, (39539902417/62500000000)⟩, ⟨247, false, (287184781439/500000000000)⟩, ⟨124, false, (20307469109/25000000000)⟩, ⟨123, false, (34691094763/62500000000)⟩, ⟨59, false, (528472559299/1000000000000)⟩, ⟨58, false, (861529/1000000)⟩, ⟨15, false, (55749096389/100000000000)⟩, ⟨48, false, (86509/200000)⟩, ⟨47, false, (1701879837/3125000000)⟩, ⟨14, false, (142037/200000)⟩, ⟨13, false, (55749096389/100000000000)⟩, ⟨35, false, (392497/500000)⟩, ⟨23, false, (204485889907/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (126560266693/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (635191/1000000)⟩, ⟨349, true, (227789046509/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (288340800087/1000000000000)⟩, ⟨346, true, (162022951969/1000000000000)⟩, ⟨134, true, (263395236429/500000000000)⟩, ⟨345, true, (107503/500000)⟩, ⟨129, true, (114672088337/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (322085854541/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (125004190929/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (242267227601/500000000000)⟩, ⟨38, true, (119600033649/1000000000000)⟩, ⟨35, true, (635191/1000000)⟩, ⟨29, true, (114672088337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 21, 22, 23, 24, 25, 26, 29, 30, 32, 34, 35, 38, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 53, 56, 57, 59, 60, 61, 62, 64, 65, 67, 68, 70, 72, 73, 74, 75, 76, 81, 82, 83, 84, 85, 86, 87, 88, 89, 93, 94, 95, 96, 97, 98, 100, 101, 103, 106, 107, 109, 110, 112, 114, 115, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [24, 52, 51, 64, 17, 10, 30], ⟨127, true, (22143/62500)⟩⟩, ⟨.polynomial 38, [56, 53, 52, 57, 17, 11, 31], ⟨137, true, (191101/500000)⟩⟩, ⟨.polynomial 39, [53, 8, 16, 12, 52, 54, 32], ⟨178, true, (273761/1000000)⟩⟩, ⟨.polynomial 40, [61, 52, 55, 58, 59, 54, 34], ⟨379, true, (67759/250000)⟩⟩, ⟨.polynomial 41, [82, 55, 70, 75, 81, 16, 47], ⟨257, true, (17031/125000)⟩⟩, ⟨.polynomial 42, [80, 52, 20, 1, 7, 53, 38], ⟨79, true, (265937/1000000)⟩⟩, ⟨.polynomial 43, [28, 78, 65], ⟨34, true, (89383/250000)⟩⟩, ⟨.polynomial 44, [49, 78, 30], ⟨45, false, (630607/1000000)⟩⟩]
def state5 : List Endpoint := [⟨45, false, (630607/1000000)⟩, ⟨34, true, (89383/250000)⟩, ⟨79, true, (265937/1000000)⟩, ⟨257, true, (17031/125000)⟩, ⟨379, true, (67759/250000)⟩, ⟨178, true, (273761/1000000)⟩, ⟨137, true, (191101/500000)⟩, ⟨127, true, (22143/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [81, 79, 31], ⟨47, true, (398529/1000000)⟩⟩, ⟨.polynomial 45, [81, 78, 12], ⟨48, true, (353923/1000000)⟩⟩, ⟨.polynomial 46, [81, 10, 61], ⟨15, true, (94769/200000)⟩⟩, ⟨.polynomial 47, [32, 80, 12], ⟨58, true, (629433/1000000)⟩⟩, ⟨.polynomial 48, [25, 81, 20], ⟨18, true, (6976/15625)⟩⟩, ⟨.polynomial 49, [81, 76, 18], ⟨235, true, (414357/1000000)⟩⟩, ⟨.polynomial 50, [49, 9, 37], ⟨245, false, (617127/1000000)⟩⟩, ⟨.polynomial 51, [10, 14, 66], ⟨125, true, (36471/62500)⟩⟩]
def state6 : List Endpoint := [⟨125, true, (36471/62500)⟩, ⟨245, false, (617127/1000000)⟩, ⟨235, true, (414357/1000000)⟩, ⟨18, true, (6976/15625)⟩, ⟨58, true, (629433/1000000)⟩, ⟨15, true, (94769/200000)⟩, ⟨48, true, (353923/1000000)⟩, ⟨47, true, (398529/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [32, 14, 67], ⟨135, true, (5497/8000)⟩⟩, ⟨.polynomial 53, [33, 13, 65], ⟨359, true, (575959/1000000)⟩⟩, ⟨.polynomial 54, [30, 25, 69], ⟨145, true, (210283/500000)⟩⟩, ⟨.polynomial 55, [70, 33, 16], ⟨158, true, (8689/15625)⟩⟩, ⟨.polynomial 56, [98, 61], ⟨28, true, (161033/1000000)⟩⟩, ⟨.polynomial 57, [10, 50], ⟨16, true, (216111/1000000)⟩⟩, ⟨.polynomial 58, [11], ⟨13, true, (94769/200000)⟩⟩, ⟨.polynomial 59, [4], ⟨134, false, (289717/500000)⟩⟩]
def state7 : List Endpoint := [⟨134, false, (289717/500000)⟩, ⟨13, true, (94769/200000)⟩, ⟨16, true, (216111/1000000)⟩, ⟨28, true, (161033/1000000)⟩, ⟨158, true, (8689/15625)⟩, ⟨145, true, (210283/500000)⟩, ⟨359, true, (575959/1000000)⟩, ⟨135, true, (5497/8000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 29, 45, 46, 14, 81, 77], ⟨468, true, (168903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [69, 79, 3, 47, 100, 8], ⟨356, true, (58077/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [70, 80, 4, 48, 17, 84, 33], ⟨467, true, (131707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [71, 81, 5, 49, 15, 46, 7], ⟨568, true, (39257/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,2, false⟩, [69, 3, 97, 100, 106, 7], ⟨26, true, (94609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [70, 4, 98, 101, 22, 103], ⟨36, true, (51293/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [71, 5, 99, 102, 103, 18], ⟨56, true, (23951/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [72, 6, 100, 103, 76, 92, 50], ⟨356, false, (365843/1000000)⟩⟩]
def state8 : List Endpoint := [⟨356, false, (365843/1000000)⟩, ⟨56, true, (23951/100000)⟩, ⟨36, true, (51293/500000)⟩, ⟨26, true, (94609/1000000)⟩, ⟨568, true, (39257/125000)⟩, ⟨467, true, (131707/500000)⟩, ⟨356, true, (58077/250000)⟩, ⟨468, true, (168903/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨356, false, (365843/1000000)⟩, ⟨56, true, (23951/100000)⟩, ⟨36, true, (51293/500000)⟩, ⟨26, true, (94609/1000000)⟩, ⟨568, true, (39257/125000)⟩, ⟨467, true, (131707/500000)⟩, ⟨356, true, (58077/250000)⟩, ⟨468, true, (168903/1000000)⟩, ⟨134, false, (289717/500000)⟩, ⟨13, true, (94769/200000)⟩, ⟨145, true, (210283/500000)⟩, ⟨359, true, (575959/1000000)⟩, ⟨135, true, (5497/8000)⟩, ⟨125, true, (36471/62500)⟩, ⟨245, false, (617127/1000000)⟩, ⟨235, true, (414357/1000000)⟩, ⟨18, true, (6976/15625)⟩, ⟨15, true, (94769/200000)⟩, ⟨45, false, (630607/1000000)⟩, ⟨34, true, (89383/250000)⟩, ⟨79, true, (265937/1000000)⟩, ⟨257, true, (17031/125000)⟩, ⟨379, true, (67759/250000)⟩, ⟨137, true, (191101/500000)⟩, ⟨17, true, (57569/200000)⟩, ⟨269, true, (171899/1000000)⟩, ⟨147, true, (5973/31250)⟩, ⟨146, true, (305129/1000000)⟩, ⟨149, true, (179613/1000000)⟩, ⟨139, true, (89407/500000)⟩, ⟨138, true, (100417/500000)⟩, ⟨126, true, (16859/100000)⟩, ⟨245, true, (28653/62500)⟩, ⟨17, false, (371491/1000000)⟩, ⟨589, false, (4721640421/8000000000)⟩, ⟨158, false, (371749330611/500000000000)⟩, ⟨459, false, (73000993373/200000000000)⟩, ⟨145, false, (236604763571/500000000000)⟩, ⟨359, false, (654043/1000000)⟩, ⟨135, false, (392497/500000)⟩, ⟨259, false, (39539902417/62500000000)⟩, ⟨124, false, (20307469109/25000000000)⟩, ⟨123, false, (34691094763/62500000000)⟩, ⟨59, false, (528472559299/1000000000000)⟩, ⟨58, false, (861529/1000000)⟩, ⟨15, false, (55749096389/100000000000)⟩, ⟨14, false, (142037/200000)⟩, ⟨35, false, (392497/500000)⟩, ⟨23, false, (204485889907/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (162022951969/1000000000000)⟩, ⟨134, true, (263395236429/500000000000)⟩, ⟨345, true, (107503/500000)⟩, ⟨129, true, (114672088337/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (125004190929/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (242267227601/500000000000)⟩, ⟨35, true, (635191/1000000)⟩, ⟨29, true, (114672088337/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 30, 32, 36, 39, 41, 42, 43, 50, 52, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 89, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 0,9, false⟩, [45, 52, 24, 67, 43, 66], ⟨79, false, (336641/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,9, false⟩, [46, 53, 25, 68, 72, 41, 61], ⟨279, false, (95827/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [47, 54, 26, 69, 21, 61, 60], ⟨347, true, (290793/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [48, 55, 27, 70, 73, 15], ⟨357, true, (220587/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [49, 56, 28, 71, 13, 43], ⟨137, false, (88809/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [50, 57, 29, 72, 74, 15], ⟨457, true, (150987/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,8, true⟩, [51, 58, 30, 73, 22, 41], ⟨178, false, (420961/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 11, 72, 8, 80, 22, 71], ⟨236, true, (127689/1000000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (127689/1000000)⟩, ⟨178, false, (420961/1000000)⟩, ⟨457, true, (150987/1000000)⟩, ⟨137, false, (88809/200000)⟩, ⟨357, true, (220587/1000000)⟩, ⟨347, true, (290793/1000000)⟩, ⟨279, false, (95827/250000)⟩, ⟨79, false, (336641/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [51, 58, 28, 75, 11, 69, 33], ⟨267, true, (107167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [51, 64, 40, 1, 41, 68, 19], ⟨456, true, (303083/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [24, 0, 71, 72, 73, 23], ⟨126, true, (182127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 38, 0, 73, 75, 67, 41], ⟨368, true, (21069/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,1, false⟩, [51, 64, 35, 8, 70, 49], ⟨147, false, (55441/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [52, 65, 36, 9, 24, 64], ⟨579, true, (2949/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 0, 36, 10, 23, 31, 80], ⟨17, true, (76443/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 67, 41, 9, 34, 85, 24], ⟨37, true, (253397/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (253397/500000)⟩, ⟨17, true, (76443/250000)⟩, ⟨579, true, (2949/31250)⟩, ⟨147, false, (55441/250000)⟩, ⟨368, true, (21069/200000)⟩, ⟨126, true, (182127/1000000)⟩, ⟨456, true, (303083/1000000)⟩, ⟨267, true, (107167/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [53, 68, 42, 10, 73, 22, 71], ⟨367, true, (162833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [53, 3, 70, 11, 80, 30, 77], ⟨127, true, (366079/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [54, 4, 71, 12, 76, 30, 47], ⟨137, true, (99573/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,5, true⟩, [55, 5, 72, 13, 55], ⟨457, false, (177637/1000000)⟩⟩, ⟨.polynomial 60, [23, 88, 82], ⟨24, true, (280609/1000000)⟩⟩, ⟨.polynomial 61, [23, 89, 78], ⟨34, true, (44701/125000)⟩⟩, ⟨.polynomial 0, [90, 87, 29], ⟨48, true, (354903/1000000)⟩⟩, ⟨.polynomial 1, [90, 8, 75], ⟨15, true, (122943/250000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (122943/250000)⟩, ⟨48, true, (354903/1000000)⟩, ⟨34, true, (44701/125000)⟩, ⟨24, true, (280609/1000000)⟩, ⟨457, false, (177637/1000000)⟩, ⟨137, true, (99573/250000)⟩, ⟨127, true, (366079/1000000)⟩, ⟨367, true, (162833/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨15, true, (122943/250000)⟩, ⟨48, true, (354903/1000000)⟩, ⟨34, true, (44701/125000)⟩, ⟨24, true, (280609/1000000)⟩, ⟨457, false, (177637/1000000)⟩, ⟨137, true, (99573/250000)⟩, ⟨127, true, (366079/1000000)⟩, ⟨367, true, (162833/1000000)⟩, ⟨37, true, (253397/500000)⟩, ⟨579, true, (2949/31250)⟩, ⟨147, false, (55441/250000)⟩, ⟨368, true, (21069/200000)⟩, ⟨456, true, (303083/1000000)⟩, ⟨267, true, (107167/1000000)⟩, ⟨236, true, (127689/1000000)⟩, ⟨178, false, (420961/1000000)⟩, ⟨457, true, (150987/1000000)⟩, ⟨137, false, (88809/200000)⟩, ⟨357, true, (220587/1000000)⟩, ⟨347, true, (290793/1000000)⟩, ⟨279, false, (95827/250000)⟩, ⟨79, false, (336641/1000000)⟩, ⟨356, false, (365843/1000000)⟩, ⟨467, true, (131707/500000)⟩, ⟨134, false, (289717/500000)⟩, ⟨13, true, (94769/200000)⟩, ⟨45, false, (630607/1000000)⟩, ⟨79, true, (265937/1000000)⟩, ⟨257, true, (17031/125000)⟩, ⟨379, true, (67759/250000)⟩, ⟨147, true, (5973/31250)⟩, ⟨149, true, (179613/1000000)⟩, ⟨139, true, (89407/500000)⟩, ⟨17, false, (371491/1000000)⟩, ⟨589, false, (4721640421/8000000000)⟩, ⟨459, false, (73000993373/200000000000)⟩, ⟨145, false, (236604763571/500000000000)⟩, ⟨135, false, (392497/500000)⟩, ⟨124, false, (20307469109/25000000000)⟩, ⟨59, false, (528472559299/1000000000000)⟩, ⟨15, false, (55749096389/100000000000)⟩, ⟨14, false, (142037/200000)⟩, ⟨35, false, (392497/500000)⟩, ⟨23, false, (204485889907/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263395236429/500000000000)⟩, ⟨345, true, (107503/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (242267227601/500000000000)⟩, ⟨35, true, (635191/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 32, 33, 42, 44, 45, 46, 50, 52, 53, 57, 58, 60, 61, 63, 65, 67, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 82, 83, 85, 86, 88, 90, 91, 93, 94, 96, 97] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [56, 27, 9], ⟨59, true, (90661/200000)⟩⟩, ⟨.polynomial 62, [15, 14, 8], ⟨237, true, (397689/1000000)⟩⟩, ⟨.polynomial 4, [55, 54, 14], ⟨245, true, (489083/1000000)⟩⟩, ⟨.polynomial 63, [56, 16, 26], ⟨247, true, (463581/1000000)⟩⟩, ⟨.polynomial 5, [32, 10, 49], ⟨125, true, (595327/1000000)⟩⟩, ⟨.polynomial 64, [23, 10, 50], ⟨135, true, (711879/1000000)⟩⟩, ⟨.polynomial 65, [24, 35, 15], ⟨359, true, (585991/1000000)⟩⟩, ⟨.polynomial 66, [23, 37, 52], ⟨145, true, (435123/1000000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (435123/1000000)⟩, ⟨359, true, (585991/1000000)⟩, ⟨135, true, (711879/1000000)⟩, ⟨125, true, (595327/1000000)⟩, ⟨247, true, (463581/1000000)⟩, ⟨245, true, (489083/1000000)⟩, ⟨237, true, (397689/1000000)⟩, ⟨59, true, (90661/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 6, [24, 54, 17], ⟨459, true, (67671/200000)⟩⟩, ⟨.polynomial 67, [12, 9, 68, 66, 50], ⟨25, true, (1611/6250)⟩⟩, ⟨.polynomial 68, [0, 65, 69, 9, 50], ⟨29, true, (118619/1000000)⟩⟩, ⟨.polynomial 69, [13, 11, 36, 68, 53], ⟨14, true, (129127/250000)⟩⟩, ⟨.polynomial 11, [15, 7, 71, 9, 50], ⟨25, true, (261651/1000000)⟩⟩, ⟨.polynomial 70, [71, 45, 38, 6, 50], ⟨39, true, (498411/1000000)⟩⟩, ⟨.polynomial 71, [38, 36, 65, 62, 8], ⟨346, false, (26969/100000)⟩⟩, ⟨.polynomial 72, [65, 26, 64, 63, 0], ⟨138, true, (118921/500000)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (118921/500000)⟩, ⟨346, false, (26969/100000)⟩, ⟨39, true, (498411/1000000)⟩, ⟨25, true, (261651/1000000)⟩, ⟨14, true, (129127/250000)⟩, ⟨29, true, (118619/1000000)⟩, ⟨25, true, (1611/6250)⟩, ⟨459, true, (67671/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [35, 0, 65, 21, 40], ⟨378, true, (183289/1000000)⟩⟩, ⟨.polynomial 74, [74, 48, 5, 8, 53], ⟨49, true, (22129/40000)⟩⟩, ⟨.polynomial 75, [19, 9, 0, 65, 44], ⟨489, true, (68003/250000)⟩⟩, ⟨.polynomial 15, [6, 64, 75, 14, 59], ⟨257, true, (1787/12500)⟩⟩, ⟨.polynomial 76, [45, 12, 20, 70, 57], ⟨14, true, (592669/1000000)⟩⟩, ⟨.polynomial 77, [0, 66, 21, 51, 57], ⟨17, true, (315111/1000000)⟩⟩, ⟨.polynomial 78, [30, 52, 0, 41, 39], ⟨47, true, (424503/1000000)⟩⟩, ⟨.polynomial 79, [31, 68, 79, 28, 56], ⟨357, true, (226581/1000000)⟩⟩]
def state14 : List Endpoint := [⟨357, true, (226581/1000000)⟩, ⟨47, true, (424503/1000000)⟩, ⟨17, true, (315111/1000000)⟩, ⟨14, true, (592669/1000000)⟩, ⟨257, true, (1787/12500)⟩, ⟨489, true, (68003/250000)⟩, ⟨49, true, (22129/40000)⟩, ⟨378, true, (183289/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨357, true, (226581/1000000)⟩, ⟨47, true, (424503/1000000)⟩, ⟨14, true, (592669/1000000)⟩, ⟨257, true, (1787/12500)⟩, ⟨489, true, (68003/250000)⟩, ⟨378, true, (183289/1000000)⟩, ⟨39, true, (498411/1000000)⟩, ⟨29, true, (118619/1000000)⟩, ⟨145, true, (435123/1000000)⟩, ⟨247, true, (463581/1000000)⟩, ⟨245, true, (489083/1000000)⟩, ⟨237, true, (397689/1000000)⟩, ⟨15, true, (122943/250000)⟩, ⟨48, true, (354903/1000000)⟩, ⟨34, true, (44701/125000)⟩, ⟨24, true, (280609/1000000)⟩, ⟨457, false, (177637/1000000)⟩, ⟨37, true, (253397/500000)⟩, ⟨147, false, (55441/250000)⟩, ⟨178, false, (420961/1000000)⟩, ⟨137, false, (88809/200000)⟩, ⟨347, true, (290793/1000000)⟩, ⟨279, false, (95827/250000)⟩, ⟨79, false, (336641/1000000)⟩, ⟨13, true, (94769/200000)⟩, ⟨147, true, (5973/31250)⟩, ⟨17, false, (371491/1000000)⟩, ⟨589, false, (4721640421/8000000000)⟩, ⟨459, false, (73000993373/200000000000)⟩, ⟨135, false, (392497/500000)⟩, ⟨59, false, (528472559299/1000000000000)⟩, ⟨23, false, (204485889907/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨134, true, (263395236429/500000000000)⟩, ⟨345, true, (107503/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (635191/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 3, 4, 5, 7, 10, 13, 16, 20, 21, 22, 24, 25, 26, 27, 28, 32, 34, 39, 41, 43, 44, 45, 49, 54, 57, 58, 59, 61, 63, 67, 68, 69, 70, 71, 74, 75, 78, 79, 80, 82, 84] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [1, 33, 40, 25, 16], ⟨17, true, (322311/1000000)⟩⟩, ⟨.polynomial 81, [2, 33, 0, 35, 19], ⟨79, true, (313187/1000000)⟩⟩, ⟨.polynomial 81, [3, 34, 1, 36, 25], ⟨147, true, (206313/1000000)⟩⟩, ⟨.polynomial 81, [26, 21, 2, 37, 35], ⟨47, false, (48043/100000)⟩⟩, ⟨.polynomial 82, [13, 37, 7, 1, 20], ⟨127, true, (408741/1000000)⟩⟩, ⟨.polynomial 83, [14, 37, 0, 39, 23], ⟨279, true, (365821/1000000)⟩⟩, ⟨.polynomial 83, [15, 38, 1, 40, 28], ⟨147, true, (105823/500000)⟩⟩, ⟨.polynomial 83, [29, 25, 2, 41, 39], ⟨247, false, (1579/3125)⟩⟩]
def state15 : List Endpoint := [⟨247, false, (1579/3125)⟩, ⟨147, true, (105823/500000)⟩, ⟨279, true, (365821/1000000)⟩, ⟨127, true, (408741/1000000)⟩, ⟨47, false, (48043/100000)⟩, ⟨147, true, (206313/1000000)⟩, ⟨79, true, (313187/1000000)⟩, ⟨17, true, (322311/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [30, 26, 17, 40, 42], ⟨127, false, (11261/25000)⟩⟩, ⟨.polynomial 84, [30, 42, 9, 2, 25], ⟨137, true, (211101/500000)⟩⟩, ⟨.polynomial 84, [31, 43, 10, 3, 30], ⟨457, true, (84449/500000)⟩⟩, ⟨.polynomial 84, [31, 27, 11, 4, 44], ⟨347, false, (66503/200000)⟩⟩, ⟨.polynomial 85, [0, 31, 17, 5, 2], ⟨478, false, (239657/1000000)⟩⟩, ⟨.polynomial 86, [34, 45, 3, 47, 31], ⟨379, true, (74751/250000)⟩⟩, ⟨.polynomial 87, [14, 46, 0, 47, 34], ⟨579, true, (110077/1000000)⟩⟩, ⟨.polynomial 88, [22, 47, 54, 9, 38], ⟨129, true, (13383/100000)⟩⟩]
def state16 : List Endpoint := [⟨129, true, (13383/100000)⟩, ⟨579, true, (110077/1000000)⟩, ⟨379, true, (74751/250000)⟩, ⟨478, false, (239657/1000000)⟩, ⟨347, false, (66503/200000)⟩, ⟨457, true, (84449/500000)⟩, ⟨137, true, (211101/500000)⟩, ⟨127, false, (11261/25000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [22, 48, 55, 2, 39], ⟨139, true, (55073/250000)⟩⟩, ⟨.polynomial 89, [49, 59, 11, 41, 1, 34, 8], ⟨39, true, (554603/1000000)⟩⟩, ⟨.polynomial 90, [7, 0, 3, 32, 52, 59, 46], ⟨37, true, (526317/1000000)⟩⟩, ⟨.polynomial 91, [39, 49, 5, 31, 2, 59, 51], ⟨35, false, (7219/10000)⟩⟩, ⟨.polynomial 91, [40, 50, 52, 61, 3, 60, 6], ⟨15, false, (259371/500000)⟩⟩, ⟨.polynomial 92, [10, 60, 6, 23, 55, 33, 47], ⟨459, true, (21313/62500)⟩⟩, ⟨.polynomial 92, [11, 61, 7, 24, 56, 34, 50], ⟨17, true, (347067/1000000)⟩⟩, ⟨.polynomial 93, [60, 0, 31, 4, 59, 63, 19], ⟨135, true, (733979/1000000)⟩⟩]
def state17 : List Endpoint := [⟨135, true, (733979/1000000)⟩, ⟨17, true, (347067/1000000)⟩, ⟨459, true, (21313/62500)⟩, ⟨15, false, (259371/500000)⟩, ⟨35, false, (7219/10000)⟩, ⟨37, true, (526317/1000000)⟩, ⟨39, true, (554603/1000000)⟩, ⟨139, true, (55073/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨135, true, (733979/1000000)⟩, ⟨17, true, (347067/1000000)⟩, ⟨459, true, (21313/62500)⟩, ⟨15, false, (259371/500000)⟩, ⟨35, false, (7219/10000)⟩, ⟨37, true, (526317/1000000)⟩, ⟨478, false, (239657/1000000)⟩, ⟨247, false, (1579/3125)⟩, ⟨47, false, (48043/100000)⟩, ⟨79, true, (313187/1000000)⟩, ⟨489, true, (68003/250000)⟩, ⟨145, true, (435123/1000000)⟩, ⟨245, true, (489083/1000000)⟩, ⟨237, true, (397689/1000000)⟩, ⟨15, true, (122943/250000)⟩, ⟨48, true, (354903/1000000)⟩, ⟨24, true, (280609/1000000)⟩, ⟨13, true, (94769/200000)⟩, ⟨589, false, (4721640421/8000000000)⟩, ⟨135, false, (392497/500000)⟩, ⟨23, false, (204485889907/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨134, true, (263395236429/500000000000)⟩, ⟨345, true, (107503/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 11, 16, 20, 22, 28, 32, 34, 35, 36, 37, 39, 48, 51, 53, 55, 57, 59, 60, 61, 62, 64] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [24, 1, 11, 5, 23, 26, 19], ⟨47, true, (56151/125000)⟩⟩, ⟨.polynomial 94, [19, 9, 23, 10, 11, 27, 3], ⟨78, false, (167979/250000)⟩⟩, ⟨.polynomial 95, [1, 27, 17, 15, 8, 22, 0], ⟨234, true, (199297/1000000)⟩⟩, ⟨.polynomial 96, [3, 19, 17, 0, 20, 15, 7], ⟨124, true, (46381/62500)⟩⟩, ⟨.polynomial 97, [25, 20, 5, 16, 30, 0, 11], ⟨15, true, (32761/62500)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (32761/62500)⟩, ⟨124, true, (46381/62500)⟩, ⟨234, true, (199297/1000000)⟩, ⟨78, false, (167979/250000)⟩, ⟨47, true, (56151/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  exact false_of_endpoints (index := areaIndex (0,5,1))
    (l := 0) (u := 8) (low := (32761/62500)) (high := (259371/500000))
    hstate18 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmmppmmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpmpp
