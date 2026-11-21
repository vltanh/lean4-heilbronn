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

/-! The scalar contradiction of the BC/FS route BoundsRmmppmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmmpmpm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (20928365349/31500500000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨345, false, (117570467/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1317979783063/7843750000000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (20928365349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((20928365349/31500500000))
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
    cap_seed hs (3,4,9) true (51938619837/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51938619837/63001000000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (52748404069/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52748404069/63001000000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmp.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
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
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(1,[346, 89]), (-1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [[(1,[14, 578]), (-1,[148, 57]), (-1,[18, 457]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 53, 39], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [48, 43, 34], ⟨349, true, (354029/1000000)⟩⟩, ⟨.polynomial 2, [81, 53, 79, 57, 11], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [59, 55, 58, 56, 13], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [79, 47, 77, 49, 26], ⟨356, true, (9419/62500)⟩⟩, ⟨.polynomial 5, [65, 51, 63, 53, 19], ⟨138, true, (103017/1000000)⟩⟩, ⟨.polynomial 6, [54, 43, 52, 46, 13], ⟨148, true, (2268/15625)⟩⟩, ⟨.polynomial 7, [82, 38, 74, 52, 25], ⟨357, true, (9419/62500)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (9419/62500)⟩, ⟨148, true, (2268/15625)⟩, ⟨138, true, (103017/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨349, true, (354029/1000000)⟩, ⟨245, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 42, 70, 1, 28], ⟨189, true, (121303/1000000)⟩⟩, ⟨.polynomial 9, [57, 41, 52, 49, 14], ⟨146, true, (173507/1000000)⟩⟩, ⟨.polynomial 10, [7, 44, 72, 65, 29], ⟨129, true, (111489/1000000)⟩⟩, ⟨.polynomial 11, [66, 36, 7, 44, 13], ⟨279, true, (115503/1000000)⟩⟩, ⟨.polynomial 12, [46, 88, 1, 82, 67, 77, 21], ⟨69, true, (115069/1000000)⟩⟩, ⟨.polynomial 13, [62, 77, 53, 85, 61, 80, 18], ⟨47, true, (74941/500000)⟩⟩, ⟨.polynomial 14, [62, 75, 4, 85, 57, 83, 30], ⟨346, true, (27931/250000)⟩⟩, ⟨.polynomial 15, [89, 68, 58, 93, 88, 69, 28], ⟨16, true, (97733/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (97733/1000000)⟩, ⟨346, true, (27931/250000)⟩, ⟨47, true, (74941/500000)⟩, ⟨69, true, (115069/1000000)⟩, ⟨279, true, (115503/1000000)⟩, ⟨129, true, (111489/1000000)⟩, ⟨146, true, (173507/1000000)⟩, ⟨189, true, (121303/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 92, 84, 75, 90, 69, 39], ⟨126, true, (11561/100000)⟩⟩, ⟨.polynomial 17, [65, 13, 60, 72, 2, 6, 28], ⟨146, true, (180993/1000000)⟩⟩, ⟨.polynomial 18, [96, 61, 71, 92, 94, 63, 30], ⟨56, true, (138693/1000000)⟩⟩, ⟨.polynomial 19, [89, 13, 80, 67, 88, 62, 41], ⟨468, true, (58767/500000)⟩⟩, ⟨.polynomial 20, [1, 14, 81, 65, 86, 63, 42], ⟨568, true, (135869/1000000)⟩⟩, ⟨.polynomial 21, [20, 64, 74, 69, 77, 66, 33], ⟨456, true, (179729/1000000)⟩⟩, ⟨.polynomial 22, [56, 81, 11, 7, 77, 65, 31], ⟨369, true, (2349/20000)⟩⟩, ⟨.polynomial 23, [98, 57, 91, 21, 97, 59, 28], ⟨49, true, (313519/1000000)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (313519/1000000)⟩, ⟨369, true, (2349/20000)⟩, ⟨456, true, (179729/1000000)⟩, ⟨568, true, (135869/1000000)⟩, ⟨468, true, (58767/500000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨146, true, (180993/1000000)⟩, ⟨126, true, (11561/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [103, 53, 0, 77, 21, 2, 32], ⟨56, true, (35811/250000)⟩⟩, ⟨.polynomial 25, [104, 53, 80, 92, 22, 63, 44], ⟨257, true, (14943/125000)⟩⟩, ⟨.polynomial 26, [60, 76, 15, 6, 81, 53, 35], ⟨689, true, (118189/1000000)⟩⟩, ⟨.polynomial 27, [102, 53, 95, 69, 101, 55, 32], ⟨79, true, (2907/25000)⟩⟩, ⟨.polynomial 28, [101, 98, 13], ⟨34, true, (74431/250000)⟩⟩, ⟨.polynomial 29, [102, 13, 72], ⟨13, true, (283733/1000000)⟩⟩, ⟨.polynomial 30, [100, 91, 10], ⟨48, true, (151767/500000)⟩⟩, ⟨.polynomial 31, [17, 3, 64], ⟨49, true, (179581/500000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (179581/500000)⟩, ⟨48, true, (151767/500000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨34, true, (74431/250000)⟩, ⟨79, true, (2907/25000)⟩, ⟨689, true, (118189/1000000)⟩, ⟨257, true, (14943/125000)⟩, ⟨56, true, (35811/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [99, 4, 60], ⟨59, true, (7557/25000)⟩⟩, ⟨.polynomial 33, [94, 20, 6], ⟨89, true, (163129/500000)⟩⟩, ⟨.polynomial 34, [93, 17, 77], ⟨123, true, (30161/100000)⟩⟩, ⟨.polynomial 35, [94, 31, 12], ⟨239, true, (341593/1000000)⟩⟩, ⟨.polynomial 36, [92, 89, 14], ⟨245, true, (365729/1000000)⟩⟩, ⟨.polynomial 37, [45, 25, 70], ⟨247, false, (83499/125000)⟩⟩, ⟨.polynomial 38, [91, 88, 17], ⟨258, true, (321869/1000000)⟩⟩, ⟨.polynomial 39, [13, 27, 67], ⟨259, true, (328047/1000000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (328047/1000000)⟩, ⟨258, true, (321869/1000000)⟩, ⟨247, false, (83499/125000)⟩, ⟨245, true, (365729/1000000)⟩, ⟨239, true, (341593/1000000)⟩, ⟨123, true, (30161/100000)⟩, ⟨89, true, (163129/500000)⟩, ⟨59, true, (7557/25000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨259, true, (328047/1000000)⟩, ⟨258, true, (321869/1000000)⟩, ⟨247, false, (83499/125000)⟩, ⟨245, true, (365729/1000000)⟩, ⟨239, true, (341593/1000000)⟩, ⟨123, true, (30161/100000)⟩, ⟨89, true, (163129/500000)⟩, ⟨59, true, (7557/25000)⟩, ⟨49, true, (179581/500000)⟩, ⟨48, true, (151767/500000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨34, true, (74431/250000)⟩, ⟨79, true, (2907/25000)⟩, ⟨257, true, (14943/125000)⟩, ⟨56, true, (35811/250000)⟩, ⟨369, true, (2349/20000)⟩, ⟨146, true, (180993/1000000)⟩, ⟨126, true, (11561/100000)⟩, ⟨346, true, (27931/250000)⟩, ⟨129, true, (111489/1000000)⟩, ⟨189, true, (121303/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨148, true, (2268/15625)⟩, ⟨138, true, (103017/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨349, true, (354029/1000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 22, 23, 25, 29, 31, 32, 33, 34, 35, 36, 38, 40, 41, 43, 44, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 93, 95, 96, 97, 98, 101, 102, 104, 107, 108, 110, 111, 113, 115, 116, 117, 119, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [79, 28], ⟨16, true, (6411/62500)⟩⟩, ⟨.polynomial 41, [8, 28], ⟨69, true, (25591/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [50, 20, 82, 84, 81, 67, 62], ⟨156, true, (76857/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 21, 83, 85, 81, 24, 62], ⟨567, true, (49747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [50, 67, 3, 86, 13, 70, 26], ⟨468, true, (26003/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [51, 68, 4, 87, 17, 67, 54], ⟨679, true, (2407/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [52, 69, 5, 88, 12, 67, 26], ⟨689, true, (2029/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [49, 60, 84, 85, 18, 75, 74], ⟨347, true, (38871/200000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (38871/200000)⟩, ⟨689, true, (2029/15625)⟩, ⟨679, true, (2407/25000)⟩, ⟨468, true, (26003/200000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (76857/250000)⟩, ⟨69, true, (25591/200000)⟩, ⟨16, true, (6411/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [49, 59, 20, 86, 94, 11, 79], ⟨247, true, (176379/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [50, 60, 21, 87, 93, 79, 34], ⟨267, true, (49187/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 3, 8, 85, 97, 84, 14], ⟨236, true, (7461/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [48, 35, 81, 0, 96, 21, 90], ⟨16, true, (36511/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 75, 29, 1, 15, 80, 72], ⟨456, true, (185763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [49, 76, 30, 2, 4, 5, 69], ⟨467, true, (147357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [50, 77, 31, 3, 85, 40, 69], ⟨469, true, (17531/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [51, 78, 32, 4, 16, 79, 67], ⟨568, true, (158893/1000000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (158893/1000000)⟩, ⟨469, true, (17531/50000)⟩, ⟨467, true, (147357/1000000)⟩, ⟨456, true, (185763/1000000)⟩, ⟨16, true, (36511/250000)⟩, ⟨236, true, (7461/62500)⟩, ⟨267, true, (49187/500000)⟩, ⟨247, true, (176379/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [51, 3, 86, 88, 87, 16], ⟨269, true, (68877/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [52, 4, 87, 89, 54, 85], ⟨356, false, (533363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [53, 5, 88, 90, 51, 75], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 35, 36, 91, 93, 85, 42], ⟨368, true, (47031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [22, 6, 10, 92, 39, 75, 69], ⟨169, true, (12447/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [53, 75, 83, 13, 26, 94, 40], ⟨127, true, (175697/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 73, 84, 43, 32, 101, 98], ⟨17, true, (139529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [53, 74, 85, 44, 86, 20, 2], ⟨167, true, (62891/500000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (62891/500000)⟩, ⟨17, true, (139529/1000000)⟩, ⟨127, true, (175697/1000000)⟩, ⟨169, true, (12447/100000)⟩, ⟨368, true, (47031/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨356, false, (533363/1000000)⟩, ⟨269, true, (68877/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨167, true, (62891/500000)⟩, ⟨17, true, (139529/1000000)⟩, ⟨127, true, (175697/1000000)⟩, ⟨368, true, (47031/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨356, false, (533363/1000000)⟩, ⟨269, true, (68877/500000)⟩, ⟨568, true, (158893/1000000)⟩, ⟨469, true, (17531/50000)⟩, ⟨467, true, (147357/1000000)⟩, ⟨456, true, (185763/1000000)⟩, ⟨16, true, (36511/250000)⟩, ⟨236, true, (7461/62500)⟩, ⟨267, true, (49187/500000)⟩, ⟨347, true, (38871/200000)⟩, ⟨679, true, (2407/25000)⟩, ⟨468, true, (26003/200000)⟩, ⟨567, true, (49747/500000)⟩, ⟨49, true, (179581/500000)⟩, ⟨48, true, (151767/500000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨34, true, (74431/250000)⟩, ⟨257, true, (14943/125000)⟩, ⟨56, true, (35811/250000)⟩, ⟨369, true, (2349/20000)⟩, ⟨129, true, (111489/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 32, 33, 34, 35, 37, 38, 39, 43, 45, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [27, 49, 52, 54, 21, 75, 20], ⟨37, true, (329249/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [5, 16, 51, 10, 66, 7], ⟨279, true, (126861/1000000)⟩⟩, ⟨.polynomial 42, [21, 40], ⟨148, true, (89981/500000)⟩⟩, ⟨.polynomial 43, [16, 18], ⟨249, true, (10961/15625)⟩⟩, ⟨.polynomial 44, [78, 15, 61], ⟨13, true, (83011/250000)⟩⟩, ⟨.polynomial 45, [77, 74, 21], ⟨48, true, (63203/200000)⟩⟩, ⟨.polynomial 46, [77, 7, 55], ⟨15, true, (325529/1000000)⟩⟩, ⟨.polynomial 47, [30, 76, 14], ⟨58, true, (395137/1000000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (395137/1000000)⟩, ⟨15, true, (325529/1000000)⟩, ⟨48, true, (63203/200000)⟩, ⟨13, true, (83011/250000)⟩, ⟨249, true, (10961/15625)⟩, ⟨148, true, (89981/500000)⟩, ⟨279, true, (126861/1000000)⟩, ⟨37, true, (329249/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [19, 77, 55], ⟨18, true, (83011/250000)⟩⟩, ⟨.polynomial 0, [75, 73, 19], ⟨245, true, (371763/1000000)⟩⟩, ⟨.polynomial 49, [32, 12, 59], ⟨125, true, (388241/1000000)⟩⟩, ⟨.polynomial 50, [75, 74, 18], ⟨258, true, (344893/1000000)⟩⟩, ⟨.polynomial 51, [34, 10, 60], ⟨259, true, (67881/200000)⟩⟩, ⟨.polynomial 1, [27, 69, 63], ⟨349, true, (76071/200000)⟩⟩, ⟨.polynomial 52, [63, 31, 14], ⟨156, true, (79569/250000)⟩⟩, ⟨.polynomial 53, [32, 63, 30], ⟨569, true, (144387/500000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (144387/500000)⟩, ⟨156, true, (79569/250000)⟩, ⟨349, true, (76071/200000)⟩, ⟨259, true, (67881/200000)⟩, ⟨258, true, (344893/1000000)⟩, ⟨125, true, (388241/1000000)⟩, ⟨245, true, (371763/1000000)⟩, ⟨18, true, (83011/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 2, [94, 41, 93, 12, 48], ⟨29, true, (109921/1000000)⟩⟩, ⟨.polynomial 3, [83, 4, 13, 81, 50], ⟨269, true, (17537/125000)⟩⟩, ⟨.polynomial 54, [77, 21, 76, 75, 23], ⟨138, true, (21993/200000)⟩⟩, ⟨.polynomial 9, [80, 4, 76, 74, 48], ⟨146, true, (38753/200000)⟩⟩, ⟨.polynomial 10, [3, 71, 90, 16, 61], ⟨129, true, (114549/1000000)⟩⟩, ⟨.polynomial 11, [17, 36, 3, 71, 25], ⟨279, true, (128389/1000000)⟩⟩, ⟨.polynomial 13, [84, 23, 77, 21, 83, 93, 51], ⟨47, true, (172433/1000000)⟩⟩, ⟨.polynomial 55, [31, 96, 47, 17, 9, 92, 60], ⟨346, true, (23981/200000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (23981/200000)⟩, ⟨47, true, (172433/1000000)⟩, ⟨279, true, (128389/1000000)⟩, ⟨129, true, (114549/1000000)⟩, ⟨146, true, (38753/200000)⟩, ⟨138, true, (21993/200000)⟩, ⟨269, true, (17537/125000)⟩, ⟨29, true, (109921/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [83, 93, 9, 97, 81, 16, 62], ⟨356, true, (153767/1000000)⟩⟩, ⟨.polynomial 57, [82, 13, 28, 14, 6, 89, 60], ⟨168, true, (26169/250000)⟩⟩, ⟨.polynomial 16, [85, 102, 19, 38, 21, 90, 71], ⟨126, true, (135971/1000000)⟩⟩, ⟨.polynomial 21, [17, 84, 91, 88, 93, 86, 61], ⟨456, true, (47749/250000)⟩⟩, ⟨.polynomial 22, [79, 40, 7, 4, 24, 85, 60], ⟨369, true, (64051/500000)⟩⟩, ⟨.polynomial 24, [107, 13, 47, 93, 12, 1, 60], ⟨56, true, (76991/500000)⟩⟩, ⟨.polynomial 25, [108, 78, 26, 101, 13, 84, 71], ⟨257, true, (757/6250)⟩⟩, ⟨.polynomial 58, [28, 102, 22, 85, 25, 80, 73], ⟨578, true, (102267/1000000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (102267/1000000)⟩, ⟨257, true, (757/6250)⟩, ⟨56, true, (76991/500000)⟩, ⟨369, true, (64051/500000)⟩, ⟨456, true, (47749/250000)⟩, ⟨126, true, (135971/1000000)⟩, ⟨168, true, (26169/250000)⟩, ⟨356, true, (153767/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [85, 33, 24, 84, 26, 81, 75], ⟨178, true, (114657/1000000)⟩⟩, ⟨.polynomial 27, [108, 79, 26, 89, 28, 81, 62], ⟨79, true, (63423/500000)⟩⟩, ⟨.polynomial 28, [108, 106, 10], ⟨34, true, (61181/200000)⟩⟩, ⟨.polynomial 31, [12, 1, 85], ⟨49, true, (392279/1000000)⟩⟩, ⟨.polynomial 34, [48, 9, 93], ⟨123, true, (348347/1000000)⟩⟩, ⟨.polynomial 36, [103, 101, 9], ⟨245, true, (94249/250000)⟩⟩, ⟨.polynomial 37, [69, 16, 88], ⟨247, false, (327553/500000)⟩⟩, ⟨.polynomial 39, [8, 17, 87], ⟨259, true, (342509/1000000)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (342509/1000000)⟩, ⟨247, false, (327553/500000)⟩, ⟨245, true, (94249/250000)⟩, ⟨123, true, (348347/1000000)⟩, ⟨49, true, (392279/1000000)⟩, ⟨34, true, (61181/200000)⟩, ⟨79, true, (63423/500000)⟩, ⟨178, true, (114657/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨259, true, (342509/1000000)⟩, ⟨247, false, (327553/500000)⟩, ⟨245, true, (94249/250000)⟩, ⟨123, true, (348347/1000000)⟩, ⟨49, true, (392279/1000000)⟩, ⟨34, true, (61181/200000)⟩, ⟨79, true, (63423/500000)⟩, ⟨178, true, (114657/1000000)⟩, ⟨578, true, (102267/1000000)⟩, ⟨257, true, (757/6250)⟩, ⟨56, true, (76991/500000)⟩, ⟨369, true, (64051/500000)⟩, ⟨456, true, (47749/250000)⟩, ⟨126, true, (135971/1000000)⟩, ⟨168, true, (26169/250000)⟩, ⟨356, true, (153767/1000000)⟩, ⟨279, true, (128389/1000000)⟩, ⟨129, true, (114549/1000000)⟩, ⟨146, true, (38753/200000)⟩, ⟨138, true, (21993/200000)⟩, ⟨269, true, (17537/125000)⟩, ⟨156, true, (79569/250000)⟩, ⟨349, true, (76071/200000)⟩, ⟨258, true, (344893/1000000)⟩, ⟨15, true, (325529/1000000)⟩, ⟨48, true, (63203/200000)⟩, ⟨13, true, (83011/250000)⟩, ⟨249, true, (10961/15625)⟩, ⟨148, true, (89981/500000)⟩, ⟨17, true, (139529/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨16, true, (36511/250000)⟩, ⟨567, true, (49747/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 25, 26, 28, 33, 34, 35, 36, 37, 41, 44, 51, 57, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 60, [55, 8, 7], ⟨158, true, (77481/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [52, 64, 32, 80, 26, 67, 29], ⟨468, true, (136679/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [49, 57, 31, 78, 7, 70, 69], ⟨347, true, (48877/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [49, 57, 9, 79, 86, 5, 30], ⟨247, true, (357369/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [50, 58, 10, 80, 85, 74, 24], ⟨267, true, (6229/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [50, 19, 79, 36, 89, 8, 78], ⟨236, true, (124537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [48, 21, 76, 0, 88, 32, 30], ⟨16, true, (160981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [48, 70, 20, 1, 3, 4, 65], ⟨467, true, (151371/1000000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (151371/1000000)⟩, ⟨16, true, (160981/1000000)⟩, ⟨236, true, (124537/1000000)⟩, ⟨267, true, (6229/62500)⟩, ⟨247, true, (357369/1000000)⟩, ⟨347, true, (48877/250000)⟩, ⟨468, true, (136679/1000000)⟩, ⟨158, true, (77481/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 71, 21, 2, 35, 30, 65], ⟨469, true, (44927/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [50, 72, 22, 3, 32, 73, 8], ⟨568, true, (169427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 73, 23, 4, 26, 72, 63], ⟨679, true, (48993/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [51, 23, 81, 82, 38, 11], ⟨269, true, (70357/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 30, 25, 83, 85, 78, 31], ⟨368, true, (237/2500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [14, 5, 8, 84, 30, 70, 66], ⟨169, true, (31569/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [51, 70, 76, 11, 17, 86, 31], ⟨127, true, (183339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 69, 77, 48, 41, 39, 90], ⟨17, true, (151243/1000000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (151243/1000000)⟩, ⟨127, true, (183339/1000000)⟩, ⟨169, true, (31569/250000)⟩, ⟨368, true, (237/2500)⟩, ⟨269, true, (70357/500000)⟩, ⟨679, true, (48993/500000)⟩, ⟨568, true, (169427/1000000)⟩, ⟨469, true, (44927/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [51, 70, 78, 49, 79, 37, 2], ⟨167, true, (127483/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 72, 75, 77, 22, 97, 43], ⟨37, true, (8743/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [48, 7, 74, 10, 45, 6], ⟨279, true, (130357/1000000)⟩⟩, ⟨.polynomial 42, [44, 64], ⟨148, true, (93681/500000)⟩⟩, ⟨.polynomial 43, [15, 9], ⟨249, true, (1409/2000)⟩⟩, ⟨.polynomial 44, [100, 14, 84], ⟨13, true, (346981/1000000)⟩⟩, ⟨.polynomial 45, [99, 96, 20], ⟨48, true, (322679/1000000)⟩⟩, ⟨.polynomial 46, [99, 7, 78], ⟨15, true, (337243/1000000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (337243/1000000)⟩, ⟨48, true, (322679/1000000)⟩, ⟨13, true, (346981/1000000)⟩, ⟨249, true, (1409/2000)⟩, ⟨148, true, (93681/500000)⟩, ⟨279, true, (130357/1000000)⟩, ⟨37, true, (8743/25000)⟩, ⟨167, true, (127483/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [34, 98, 14], ⟨58, true, (416409/1000000)⟩⟩, ⟨.polynomial 48, [18, 99, 39], ⟨18, true, (358657/1000000)⟩⟩, ⟨.polynomial 61, [20, 39, 89], ⟨123, true, (88377/250000)⟩⟩, ⟨.polynomial 49, [36, 12, 82], ⟨125, true, (397459/1000000)⟩⟩, ⟨.polynomial 50, [98, 97, 18], ⟨258, true, (355427/1000000)⟩⟩, ⟨.polynomial 51, [38, 10, 83], ⟨259, true, (344477/1000000)⟩⟩, ⟨.polynomial 1, [27, 92, 86], ⟨349, true, (95377/250000)⟩⟩, ⟨.polynomial 52, [86, 63, 14], ⟨156, true, (319977/1000000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (319977/1000000)⟩, ⟨349, true, (95377/250000)⟩, ⟨259, true, (344477/1000000)⟩, ⟨258, true, (355427/1000000)⟩, ⟨125, true, (397459/1000000)⟩, ⟨123, true, (88377/250000)⟩, ⟨18, true, (358657/1000000)⟩, ⟨58, true, (416409/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨156, true, (319977/1000000)⟩, ⟨349, true, (95377/250000)⟩, ⟨259, true, (344477/1000000)⟩, ⟨258, true, (355427/1000000)⟩, ⟨125, true, (397459/1000000)⟩, ⟨123, true, (88377/250000)⟩, ⟨18, true, (358657/1000000)⟩, ⟨58, true, (416409/1000000)⟩, ⟨15, true, (337243/1000000)⟩, ⟨48, true, (322679/1000000)⟩, ⟨13, true, (346981/1000000)⟩, ⟨249, true, (1409/2000)⟩, ⟨148, true, (93681/500000)⟩, ⟨37, true, (8743/25000)⟩, ⟨17, true, (151243/1000000)⟩, ⟨368, true, (237/2500)⟩, ⟨679, true, (48993/500000)⟩, ⟨469, true, (44927/125000)⟩, ⟨16, true, (160981/1000000)⟩, ⟨236, true, (124537/1000000)⟩, ⟨245, true, (94249/250000)⟩, ⟨49, true, (392279/1000000)⟩, ⟨369, true, (64051/500000)⟩, ⟨129, true, (114549/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 21, 23, 25, 26, 34, 36, 43, 49, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [25, 47, 16], ⟨569, true, (3631/12500)⟩⟩, ⟨.polynomial 2, [77, 24, 76, 12, 33], ⟨29, true, (111213/1000000)⟩⟩, ⟨.polynomial 3, [66, 4, 13, 65, 35], ⟨269, true, (141383/1000000)⟩⟩, ⟨.polynomial 5, [8, 62, 69, 63, 39], ⟨138, true, (113517/1000000)⟩⟩, ⟨.polynomial 9, [64, 4, 60, 58, 33], ⟨146, true, (97321/500000)⟩⟩, ⟨.polynomial 10, [3, 55, 73, 16, 46], ⟨129, true, (7207/62500)⟩⟩, ⟨.polynomial 11, [17, 22, 3, 55, 30], ⟨279, true, (32731/250000)⟩⟩, ⟨.polynomial 13, [68, 21, 61, 20, 67, 76, 36], ⟨47, true, (903/5000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (903/5000)⟩, ⟨279, true, (32731/250000)⟩, ⟨129, true, (7207/62500)⟩, ⟨146, true, (97321/500000)⟩, ⟨138, true, (113517/1000000)⟩, ⟨269, true, (141383/1000000)⟩, ⟨29, true, (111213/1000000)⟩, ⟨569, true, (3631/12500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [25, 79, 30, 17, 9, 75, 45], ⟨346, true, (5031/40000)⟩⟩, ⟨.polynomial 56, [67, 76, 9, 80, 65, 16, 47], ⟨356, true, (31321/200000)⟩⟩, ⟨.polynomial 57, [66, 13, 25, 14, 6, 73, 45], ⟨168, true, (107957/1000000)⟩⟩, ⟨.polynomial 16, [69, 85, 19, 30, 21, 74, 56], ⟨126, true, (141137/1000000)⟩⟩, ⟨.polynomial 21, [32, 68, 75, 72, 76, 70, 46], ⟨456, true, (95867/500000)⟩⟩, ⟨.polynomial 22, [63, 32, 7, 4, 24, 69, 45], ⟨369, true, (130939/1000000)⟩⟩, ⟨.polynomial 24, [90, 13, 35, 77, 12, 1, 45], ⟨56, true, (79207/500000)⟩⟩, ⟨.polynomial 25, [91, 62, 26, 84, 13, 68, 56], ⟨257, true, (30399/250000)⟩⟩]
def state18 : List Endpoint := [⟨257, true, (30399/250000)⟩, ⟨56, true, (79207/500000)⟩, ⟨369, true, (130939/1000000)⟩, ⟨456, true, (95867/500000)⟩, ⟨126, true, (141137/1000000)⟩, ⟨168, true, (107957/1000000)⟩, ⟨356, true, (31321/200000)⟩, ⟨346, true, (5031/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [28, 85, 22, 69, 25, 64, 58], ⟨578, true, (107291/1000000)⟩⟩, ⟨.polynomial 59, [69, 31, 24, 68, 26, 65, 60], ⟨178, true, (120001/1000000)⟩⟩, ⟨.polynomial 27, [91, 64, 26, 73, 28, 65, 47], ⟨79, true, (129673/1000000)⟩⟩, ⟨.polynomial 28, [91, 89, 10], ⟨34, true, (12471/40000)⟩⟩, ⟨.polynomial 31, [12, 1, 69], ⟨49, true, (403273/1000000)⟩⟩, ⟨.polynomial 34, [40, 9, 77], ⟨123, true, (179337/500000)⟩⟩, ⟨.polynomial 36, [86, 85, 9], ⟨245, true, (188867/500000)⟩⟩, ⟨.polynomial 37, [54, 16, 72], ⟨247, false, (652571/1000000)⟩⟩]
def state19 : List Endpoint := [⟨247, false, (652571/1000000)⟩, ⟨245, true, (188867/500000)⟩, ⟨123, true, (179337/500000)⟩, ⟨49, true, (403273/1000000)⟩, ⟨34, true, (12471/40000)⟩, ⟨79, true, (129673/1000000)⟩, ⟨178, true, (120001/1000000)⟩, ⟨578, true, (107291/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 39, [8, 17, 71], ⟨259, true, (4319/12500)⟩⟩, ⟨.polynomial 60, [73, 8, 7], ⟨158, true, (80073/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 82, 44, 98, 35, 85, 38], ⟨468, true, (138661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 75, 41, 96, 7, 88, 87], ⟨347, true, (39267/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 75, 9, 97, 104, 5, 39], ⟨247, true, (89589/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [68, 76, 10, 98, 103, 92, 26], ⟨267, true, (99817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 19, 97, 48, 107, 8, 96], ⟨236, true, (31453/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [66, 21, 94, 0, 106, 41, 39], ⟨16, true, (165177/1000000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (165177/1000000)⟩, ⟨236, true, (31453/250000)⟩, ⟨267, true, (99817/1000000)⟩, ⟨247, true, (89589/250000)⟩, ⟨347, true, (39267/200000)⟩, ⟨468, true, (138661/1000000)⟩, ⟨158, true, (80073/250000)⟩, ⟨259, true, (4319/12500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [66, 88, 20, 1, 3, 4, 83], ⟨467, true, (152489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 89, 21, 2, 44, 34, 83], ⟨469, true, (180439/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 90, 22, 3, 37, 91, 8], ⟨568, true, (86653/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 91, 23, 4, 28, 90, 81], ⟨679, true, (98343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [69, 23, 99, 100, 47, 11], ⟨269, true, (35381/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 32, 25, 101, 103, 96, 33], ⟨368, true, (11897/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [14, 5, 8, 102, 32, 88, 84], ⟨169, true, (15833/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 88, 94, 11, 17, 104, 33], ⟨127, true, (37019/200000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (37019/200000)⟩, ⟨169, true, (15833/125000)⟩, ⟨368, true, (11897/125000)⟩, ⟨269, true, (35381/250000)⟩, ⟨679, true, (98343/1000000)⟩, ⟨568, true, (86653/500000)⟩, ⟨469, true, (180439/500000)⟩, ⟨467, true, (152489/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨127, true, (37019/200000)⟩, ⟨169, true, (15833/125000)⟩, ⟨368, true, (11897/125000)⟩, ⟨269, true, (35381/250000)⟩, ⟨679, true, (98343/1000000)⟩, ⟨568, true, (86653/500000)⟩, ⟨469, true, (180439/500000)⟩, ⟨467, true, (152489/1000000)⟩, ⟨16, true, (165177/1000000)⟩, ⟨236, true, (31453/250000)⟩, ⟨267, true, (99817/1000000)⟩, ⟨347, true, (39267/200000)⟩, ⟨468, true, (138661/1000000)⟩, ⟨245, true, (188867/500000)⟩, ⟨49, true, (403273/1000000)⟩, ⟨34, true, (12471/40000)⟩, ⟨257, true, (30399/250000)⟩, ⟨56, true, (79207/500000)⟩, ⟨369, true, (130939/1000000)⟩, ⟨126, true, (141137/1000000)⟩, ⟨168, true, (107957/1000000)⟩, ⟨129, true, (7207/62500)⟩, ⟨156, true, (319977/1000000)⟩, ⟨15, true, (337243/1000000)⟩, ⟨48, true, (322679/1000000)⟩, ⟨13, true, (346981/1000000)⟩, ⟨249, true, (1409/2000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 19, 20, 24, 25, 26, 28, 29, 34, 40, 48, 49, 50, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [31, 50, 58, 29, 25, 23, 71], ⟨17, true, (77267/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [32, 51, 59, 30, 60, 23, 2], ⟨167, true, (127771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 53, 56, 58, 17, 78, 27], ⟨37, true, (356133/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [30, 7, 55, 10, 29, 6], ⟨279, true, (65673/500000)⟩⟩, ⟨.polynomial 42, [28, 45], ⟨148, true, (191313/1000000)⟩⟩, ⟨.polynomial 43, [15, 9], ⟨249, true, (70501/100000)⟩⟩, ⟨.polynomial 44, [81, 14, 65], ⟨13, true, (351177/1000000)⟩⟩, ⟨.polynomial 45, [80, 77, 19], ⟨48, true, (324661/1000000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (324661/1000000)⟩, ⟨13, true, (351177/1000000)⟩, ⟨249, true, (70501/100000)⟩, ⟨148, true, (191313/1000000)⟩, ⟨279, true, (65673/500000)⟩, ⟨37, true, (356133/1000000)⟩, ⟨167, true, (127771/1000000)⟩, ⟨17, true, (77267/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 46, [80, 7, 59], ⟨15, true, (170267/500000)⟩⟩, ⟨.polynomial 47, [26, 79, 14], ⟨58, true, (5309/12500)⟩⟩, ⟨.polynomial 48, [18, 80, 30], ⟨18, true, (183067/500000)⟩⟩, ⟨.polynomial 61, [20, 30, 70], ⟨123, true, (359949/1000000)⟩⟩, ⟨.polynomial 49, [28, 12, 63], ⟨125, true, (399691/1000000)⟩⟩, ⟨.polynomial 50, [79, 78, 18], ⟨258, true, (179653/500000)⟩⟩, ⟨.polynomial 51, [30, 10, 64], ⟨259, true, (172971/500000)⟩⟩, ⟨.polynomial 1, [26, 73, 67], ⟨349, true, (76467/200000)⟩⟩]
def state23 : List Endpoint := [⟨349, true, (76467/200000)⟩, ⟨259, true, (172971/500000)⟩, ⟨258, true, (179653/500000)⟩, ⟨125, true, (399691/1000000)⟩, ⟨123, true, (359949/1000000)⟩, ⟨18, true, (183067/500000)⟩, ⟨58, true, (5309/12500)⟩, ⟨15, true, (170267/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 52, [67, 44, 14], ⟨156, true, (64053/200000)⟩⟩, ⟨.polynomial 53, [45, 67, 21], ⟨569, true, (290837/1000000)⟩⟩, ⟨.polynomial 2, [97, 39, 96, 12, 53], ⟨29, true, (11151/100000)⟩⟩, ⟨.polynomial 3, [86, 4, 13, 85, 55], ⟨269, true, (2833/20000)⟩⟩, ⟨.polynomial 5, [8, 82, 89, 83, 59], ⟨138, true, (14303/125000)⟩⟩, ⟨.polynomial 9, [84, 4, 80, 78, 53], ⟨146, true, (194791/1000000)⟩⟩, ⟨.polynomial 10, [3, 75, 93, 16, 66], ⟨129, true, (28867/250000)⟩⟩, ⟨.polynomial 11, [17, 27, 3, 75, 50], ⟨279, true, (32861/250000)⟩⟩]
def state24 : List Endpoint := [⟨279, true, (32861/250000)⟩, ⟨129, true, (28867/250000)⟩, ⟨146, true, (194791/1000000)⟩, ⟨138, true, (14303/125000)⟩, ⟨269, true, (2833/20000)⟩, ⟨29, true, (11151/100000)⟩, ⟨569, true, (290837/1000000)⟩, ⟨156, true, (64053/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 13, [88, 23, 81, 21, 87, 96, 56], ⟨47, true, (36621/200000)⟩⟩, ⟨.polynomial 55, [31, 99, 43, 17, 9, 95, 65], ⟨346, true, (127359/1000000)⟩⟩, ⟨.polynomial 56, [87, 96, 9, 100, 85, 16, 67], ⟨356, true, (157667/1000000)⟩⟩, ⟨.polynomial 57, [86, 13, 29, 14, 6, 93, 65], ⟨168, true, (109029/1000000)⟩⟩, ⟨.polynomial 16, [89, 105, 19, 37, 21, 94, 76], ⟨126, true, (71273/500000)⟩⟩, ⟨.polynomial 21, [42, 88, 95, 92, 96, 90, 66], ⟨456, true, (95919/500000)⟩⟩, ⟨.polynomial 22, [83, 39, 7, 4, 24, 89, 65], ⟨369, true, (13163/100000)⟩⟩, ⟨.polynomial 24, [110, 13, 45, 97, 12, 1, 65], ⟨56, true, (39943/250000)⟩⟩]
def state25 : List Endpoint := [⟨56, true, (39943/250000)⟩, ⟨369, true, (13163/100000)⟩, ⟨456, true, (95919/500000)⟩, ⟨126, true, (71273/500000)⟩, ⟨168, true, (109029/1000000)⟩, ⟨356, true, (157667/1000000)⟩, ⟨346, true, (127359/1000000)⟩, ⟨47, true, (36621/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨56, true, (39943/250000)⟩, ⟨369, true, (13163/100000)⟩, ⟨456, true, (95919/500000)⟩, ⟨126, true, (71273/500000)⟩, ⟨168, true, (109029/1000000)⟩, ⟨356, true, (157667/1000000)⟩, ⟨346, true, (127359/1000000)⟩, ⟨47, true, (36621/200000)⟩, ⟨279, true, (32861/250000)⟩, ⟨129, true, (28867/250000)⟩, ⟨146, true, (194791/1000000)⟩, ⟨138, true, (14303/125000)⟩, ⟨29, true, (11151/100000)⟩, ⟨156, true, (64053/200000)⟩, ⟨349, true, (76467/200000)⟩, ⟨258, true, (179653/500000)⟩, ⟨18, true, (183067/500000)⟩, ⟨58, true, (5309/12500)⟩, ⟨15, true, (170267/500000)⟩, ⟨48, true, (324661/1000000)⟩, ⟨13, true, (351177/1000000)⟩, ⟨249, true, (70501/100000)⟩, ⟨148, true, (191313/1000000)⟩, ⟨17, true, (77267/500000)⟩, ⟨16, true, (165177/1000000)⟩, ⟨236, true, (31453/250000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 31, 40, 41, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 25, [78, 49, 21, 71, 12, 55, 43], ⟨257, true, (60843/500000)⟩⟩, ⟨.polynomial 58, [23, 72, 17, 56, 20, 51, 45], ⟨578, true, (108947/1000000)⟩⟩, ⟨.polynomial 59, [56, 25, 19, 55, 21, 52, 47], ⟨178, true, (15229/125000)⟩⟩, ⟨.polynomial 27, [78, 51, 21, 60, 23, 52, 34], ⟨79, true, (32617/250000)⟩⟩, ⟨.polynomial 28, [78, 76, 10], ⟨34, true, (313359/1000000)⟩⟩, ⟨.polynomial 31, [12, 1, 56], ⟨49, true, (406573/1000000)⟩⟩, ⟨.polynomial 34, [31, 9, 64], ⟨123, true, (180679/500000)⟩⟩, ⟨.polynomial 36, [73, 72, 9], ⟨245, true, (188919/500000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (188919/500000)⟩, ⟨123, true, (180679/500000)⟩, ⟨49, true, (406573/1000000)⟩, ⟨34, true, (313359/1000000)⟩, ⟨79, true, (32617/250000)⟩, ⟨178, true, (15229/125000)⟩, ⟨578, true, (108947/1000000)⟩, ⟨257, true, (60843/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [41, 16, 59], ⟨247, false, (652051/1000000)⟩⟩, ⟨.polynomial 39, [8, 17, 58], ⟨259, true, (34613/100000)⟩⟩, ⟨.polynomial 60, [60, 8, 7], ⟨158, true, (323779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [57, 69, 35, 85, 30, 72, 33], ⟨468, true, (139497/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 62, 35, 83, 88, 77, 15], ⟨267, true, (99981/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [55, 63, 36, 84, 8, 76, 75], ⟨347, true, (98279/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [55, 63, 10, 85, 92, 6, 35], ⟨247, true, (44821/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 19, 84, 39, 94, 8, 83], ⟨236, true, (1971/15625)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (1971/15625)⟩, ⟨247, true, (44821/125000)⟩, ⟨347, true, (98279/500000)⟩, ⟨267, true, (99981/1000000)⟩, ⟨468, true, (139497/1000000)⟩, ⟨158, true, (323779/1000000)⟩, ⟨259, true, (34613/100000)⟩, ⟨247, false, (652051/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [53, 21, 81, 0, 93, 36, 34], ⟨16, true, (83177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [53, 75, 20, 1, 2, 3, 70], ⟨467, true, (38197/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [54, 76, 21, 2, 39, 32, 70], ⟨469, true, (90337/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [55, 77, 22, 3, 34, 78, 8], ⟨568, true, (87317/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 78, 23, 4, 28, 77, 68], ⟨679, true, (98417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [56, 23, 86, 87, 42, 11], ⟨269, true, (5667/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 32, 25, 88, 90, 83, 33], ⟨368, true, (95273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [14, 5, 10, 89, 32, 75, 71], ⟨169, true, (1981/15625)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (1981/15625)⟩, ⟨368, true, (95273/1000000)⟩, ⟨269, true, (5667/40000)⟩, ⟨679, true, (98417/1000000)⟩, ⟨568, true, (87317/500000)⟩, ⟨469, true, (90337/250000)⟩, ⟨467, true, (38197/250000)⟩, ⟨16, true, (83177/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [56, 75, 81, 10, 17, 91, 33], ⟨127, true, (185519/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 74, 82, 53, 45, 43, 95], ⟨17, true, (155459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [56, 75, 83, 54, 84, 39, 2], ⟨167, true, (12783/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 77, 80, 82, 22, 102, 47], ⟨37, true, (357891/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [54, 7, 79, 10, 49, 6], ⟨279, true, (131531/1000000)⟩⟩, ⟨.polynomial 42, [48, 69], ⟨148, true, (24061/125000)⟩⟩, ⟨.polynomial 43, [17, 9], ⟨249, true, (22039/31250)⟩⟩, ⟨.polynomial 44, [105, 14, 89], ⟨13, true, (176177/500000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (176177/500000)⟩, ⟨249, true, (22039/31250)⟩, ⟨148, true, (24061/125000)⟩, ⟨279, true, (131531/1000000)⟩, ⟨37, true, (357891/1000000)⟩, ⟨167, true, (12783/100000)⟩, ⟨17, true, (155459/1000000)⟩, ⟨127, true, (185519/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (176177/500000)⟩, ⟨249, true, (22039/31250)⟩, ⟨148, true, (24061/125000)⟩, ⟨279, true, (131531/1000000)⟩, ⟨37, true, (357891/1000000)⟩, ⟨167, true, (12783/100000)⟩, ⟨17, true, (155459/1000000)⟩, ⟨127, true, (185519/1000000)⟩, ⟨368, true, (95273/1000000)⟩, ⟨679, true, (98417/1000000)⟩, ⟨568, true, (87317/500000)⟩, ⟨469, true, (90337/250000)⟩, ⟨16, true, (83177/500000)⟩, ⟨236, true, (1971/15625)⟩, ⟨347, true, (98279/500000)⟩, ⟨468, true, (139497/1000000)⟩, ⟨245, true, (188919/500000)⟩, ⟨49, true, (406573/1000000)⟩, ⟨257, true, (60843/500000)⟩, ⟨56, true, (39943/250000)⟩, ⟨369, true, (13163/100000)⟩, ⟨126, true, (71273/500000)⟩, ⟨168, true, (109029/1000000)⟩, ⟨129, true, (28867/250000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 18, 20, 24, 26, 31, 32, 33, 35, 36, 41, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [69, 66, 15], ⟨48, true, (325497/1000000)⟩⟩, ⟨.polynomial 46, [69, 7, 48], ⟨15, true, (341459/1000000)⟩⟩, ⟨.polynomial 47, [21, 68, 12], ⟨58, true, (213703/500000)⟩⟩, ⟨.polynomial 48, [15, 69, 25], ⟨18, true, (368383/1000000)⟩⟩, ⟨.polynomial 61, [17, 25, 59], ⟨123, true, (36169/100000)⟩⟩, ⟨.polynomial 49, [23, 12, 52], ⟨125, true, (80041/200000)⟩⟩, ⟨.polynomial 50, [68, 67, 16], ⟨258, true, (180317/500000)⟩⟩, ⟨.polynomial 51, [25, 10, 53], ⟨259, true, (346217/1000000)⟩⟩]
def state30 : List Endpoint := [⟨259, true, (346217/1000000)⟩, ⟨258, true, (180317/500000)⟩, ⟨125, true, (80041/200000)⟩, ⟨123, true, (36169/100000)⟩, ⟨18, true, (368383/1000000)⟩, ⟨58, true, (213703/500000)⟩, ⟨15, true, (341459/1000000)⟩, ⟨48, true, (325497/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 1, [22, 62, 56], ⟨349, true, (191279/500000)⟩⟩, ⟨.polynomial 52, [56, 34, 14], ⟨156, true, (80081/250000)⟩⟩, ⟨.polynomial 53, [35, 56, 19], ⟨569, true, (290911/1000000)⟩⟩, ⟨.polynomial 2, [86, 34, 85, 12, 42], ⟨29, true, (22317/200000)⟩⟩, ⟨.polynomial 3, [75, 4, 13, 74, 44], ⟨269, true, (141719/1000000)⟩⟩, ⟨.polynomial 5, [8, 71, 78, 72, 48], ⟨138, true, (114669/1000000)⟩⟩, ⟨.polynomial 9, [73, 4, 69, 67, 42], ⟨146, true, (194821/1000000)⟩⟩, ⟨.polynomial 10, [3, 64, 82, 16, 55], ⟨129, true, (115519/1000000)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (115519/1000000)⟩, ⟨146, true, (194821/1000000)⟩, ⟨138, true, (114669/1000000)⟩, ⟨269, true, (141719/1000000)⟩, ⟨29, true, (22317/200000)⟩, ⟨569, true, (290911/1000000)⟩, ⟨156, true, (80081/250000)⟩, ⟨349, true, (191279/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 11, [17, 25, 3, 64, 40], ⟨279, true, (5263/40000)⟩⟩, ⟨.polynomial 13, [77, 23, 70, 21, 76, 85, 45], ⟨47, true, (36759/200000)⟩⟩, ⟨.polynomial 55, [29, 88, 38, 17, 9, 84, 54], ⟨346, true, (63907/500000)⟩⟩, ⟨.polynomial 56, [76, 85, 9, 89, 74, 16, 56], ⟨356, true, (79003/500000)⟩⟩, ⟨.polynomial 57, [75, 13, 28, 14, 6, 82, 54], ⟨168, true, (5467/50000)⟩⟩, ⟨.polynomial 16, [78, 94, 19, 34, 21, 83, 65], ⟨126, true, (142933/1000000)⟩⟩, ⟨.polynomial 21, [38, 77, 84, 81, 85, 79, 55], ⟨456, true, (47963/250000)⟩⟩, ⟨.polynomial 22, [72, 36, 7, 4, 24, 78, 54], ⟨369, true, (32957/250000)⟩⟩]
def state32 : List Endpoint := [⟨369, true, (32957/250000)⟩, ⟨456, true, (47963/250000)⟩, ⟨126, true, (142933/1000000)⟩, ⟨168, true, (5467/50000)⟩, ⟨356, true, (79003/500000)⟩, ⟨346, true, (63907/500000)⟩, ⟨47, true, (36759/200000)⟩, ⟨279, true, (5263/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 24, [99, 13, 41, 86, 12, 1, 54], ⟨56, true, (40041/250000)⟩⟩, ⟨.polynomial 25, [100, 71, 26, 93, 13, 77, 65], ⟨257, true, (3043/25000)⟩⟩, ⟨.polynomial 58, [28, 94, 22, 78, 25, 73, 67], ⟨578, true, (109473/1000000)⟩⟩, ⟨.polynomial 59, [78, 33, 24, 77, 26, 74, 69], ⟨178, true, (122431/1000000)⟩⟩, ⟨.polynomial 27, [100, 73, 26, 82, 28, 74, 56], ⟨79, true, (130691/1000000)⟩⟩, ⟨.polynomial 28, [100, 98, 10], ⟨34, true, (156907/500000)⟩⟩, ⟨.polynomial 31, [12, 1, 78], ⟨49, true, (203743/500000)⟩⟩, ⟨.polynomial 34, [44, 9, 86], ⟨123, true, (362077/1000000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (362077/1000000)⟩, ⟨49, true, (203743/500000)⟩, ⟨34, true, (156907/500000)⟩, ⟨79, true, (130691/1000000)⟩, ⟨178, true, (122431/1000000)⟩, ⟨578, true, (109473/1000000)⟩, ⟨257, true, (3043/25000)⟩, ⟨56, true, (40041/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [95, 94, 9], ⟨245, true, (94463/250000)⟩⟩, ⟨.polynomial 37, [63, 16, 81], ⟨247, false, (8149/12500)⟩⟩, ⟨.polynomial 39, [8, 17, 80], ⟨259, true, (69259/200000)⟩⟩, ⟨.polynomial 60, [82, 8, 7], ⟨158, true, (40613/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [79, 91, 48, 107, 35, 94, 38], ⟨468, true, (6989/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [76, 84, 43, 105, 110, 99, 15], ⟨267, true, (25009/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [77, 85, 44, 106, 8, 98, 97], ⟨347, true, (98311/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [77, 85, 10, 107, 114, 6, 40], ⟨247, true, (358637/1000000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (358637/1000000)⟩, ⟨347, true, (98311/500000)⟩, ⟨267, true, (25009/250000)⟩, ⟨468, true, (6989/50000)⟩, ⟨158, true, (40613/125000)⟩, ⟨259, true, (69259/200000)⟩, ⟨247, false, (8149/12500)⟩, ⟨245, true, (94463/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨247, true, (358637/1000000)⟩, ⟨347, true, (98311/500000)⟩, ⟨267, true, (25009/250000)⟩, ⟨468, true, (6989/50000)⟩, ⟨158, true, (40613/125000)⟩, ⟨259, true, (69259/200000)⟩, ⟨247, false, (8149/12500)⟩, ⟨245, true, (94463/250000)⟩, ⟨123, true, (362077/1000000)⟩, ⟨49, true, (203743/500000)⟩, ⟨257, true, (3043/25000)⟩, ⟨56, true, (40041/250000)⟩, ⟨369, true, (32957/250000)⟩, ⟨456, true, (47963/250000)⟩, ⟨126, true, (142933/1000000)⟩, ⟨168, true, (5467/50000)⟩, ⟨356, true, (79003/500000)⟩, ⟨279, true, (5263/40000)⟩, ⟨129, true, (115519/1000000)⟩, ⟨146, true, (194821/1000000)⟩, ⟨138, true, (114669/1000000)⟩, ⟨156, true, (80081/250000)⟩, ⟨349, true, (191279/500000)⟩, ⟨258, true, (180317/500000)⟩, ⟨15, true, (341459/1000000)⟩, ⟨48, true, (325497/1000000)⟩, ⟨13, true, (176177/500000)⟩, ⟨249, true, (22039/31250)⟩, ⟨16, true, (83177/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 30, 31, 33, 38, 39, 40, 41, 52, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [42, 15, 71, 28, 81, 8, 70], ⟨236, true, (126233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [40, 17, 68, 0, 80, 27, 25], ⟨16, true, (41671/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [40, 62, 16, 1, 2, 3, 57], ⟨467, true, (19109/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [41, 63, 17, 2, 30, 25, 57], ⟨469, true, (36149/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [42, 64, 18, 3, 27, 65, 8], ⟨568, true, (175067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [43, 65, 19, 4, 22, 64, 55], ⟨679, true, (19687/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [43, 19, 73, 74, 33, 11], ⟨269, true, (141729/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [43, 26, 21, 75, 77, 70, 27], ⟨368, true, (95299/1000000)⟩⟩]
def state35 : List Endpoint := [⟨368, true, (95299/1000000)⟩, ⟨269, true, (141729/1000000)⟩, ⟨679, true, (19687/200000)⟩, ⟨568, true, (175067/1000000)⟩, ⟨469, true, (36149/100000)⟩, ⟨467, true, (19109/125000)⟩, ⟨16, true, (41671/250000)⟩, ⟨236, true, (126233/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [14, 5, 10, 76, 26, 62, 58], ⟨169, true, (126821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [43, 62, 68, 10, 17, 78, 27], ⟨127, true, (185639/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 61, 69, 41, 36, 34, 82], ⟨17, true, (77859/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [43, 62, 70, 42, 71, 32, 2], ⟨167, true, (25569/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [41, 6, 65, 9, 39, 5], ⟨279, true, (131597/1000000)⟩⟩, ⟨.polynomial 42, [38, 55], ⟨148, true, (24123/125000)⟩⟩, ⟨.polynomial 43, [16, 8], ⟨249, true, (705321/1000000)⟩⟩, ⟨.polynomial 44, [91, 13, 75], ⟨13, true, (88171/250000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (88171/250000)⟩, ⟨249, true, (705321/1000000)⟩, ⟨148, true, (24123/125000)⟩, ⟨279, true, (131597/1000000)⟩, ⟨167, true, (25569/200000)⟩, ⟨17, true, (77859/500000)⟩, ⟨127, true, (185639/1000000)⟩, ⟨169, true, (126821/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [90, 87, 19], ⟨48, true, (16289/50000)⟩⟩, ⟨.polynomial 46, [90, 6, 69], ⟨15, true, (170859/500000)⟩⟩, ⟨.polynomial 47, [29, 89, 13], ⟨58, true, (428231/1000000)⟩⟩, ⟨.polynomial 48, [17, 90, 34], ⟨18, true, (5766/15625)⟩⟩, ⟨.polynomial 61, [19, 34, 80], ⟨123, true, (181083/500000)⟩⟩, ⟨.polynomial 49, [31, 11, 73], ⟨125, true, (400359/1000000)⟩⟩, ⟨.polynomial 50, [89, 88, 17], ⟨258, true, (361067/1000000)⟩⟩, ⟨.polynomial 51, [33, 10, 74], ⟨259, true, (346317/1000000)⟩⟩]
def state37 : List Endpoint := [⟨259, true, (346317/1000000)⟩, ⟨258, true, (361067/1000000)⟩, ⟨125, true, (400359/1000000)⟩, ⟨123, true, (181083/500000)⟩, ⟨18, true, (5766/15625)⟩, ⟨58, true, (428231/1000000)⟩, ⟨15, true, (170859/500000)⟩, ⟨48, true, (16289/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 1, [25, 83, 77], ⟨349, true, (191311/500000)⟩⟩, ⟨.polynomial 52, [77, 55, 13], ⟨156, true, (320339/1000000)⟩⟩, ⟨.polynomial 53, [56, 77, 20], ⟨569, true, (290929/1000000)⟩⟩, ⟨.polynomial 2, [107, 45, 106, 12, 63], ⟨29, true, (111609/1000000)⟩⟩, ⟨.polynomial 3, [96, 4, 13, 95, 65], ⟨269, true, (70871/500000)⟩⟩, ⟨.polynomial 5, [8, 92, 99, 93, 69], ⟨138, true, (114737/1000000)⟩⟩, ⟨.polynomial 9, [94, 4, 90, 88, 63], ⟨146, true, (194829/1000000)⟩⟩, ⟨.polynomial 10, [3, 85, 103, 16, 76], ⟨129, true, (23107/200000)⟩⟩]
def state38 : List Endpoint := [⟨129, true, (23107/200000)⟩, ⟨146, true, (194829/1000000)⟩, ⟨138, true, (114737/1000000)⟩, ⟨269, true, (70871/500000)⟩, ⟨29, true, (111609/1000000)⟩, ⟨569, true, (290929/1000000)⟩, ⟨156, true, (320339/1000000)⟩, ⟨349, true, (191311/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨129, true, (23107/200000)⟩, ⟨146, true, (194829/1000000)⟩, ⟨138, true, (114737/1000000)⟩, ⟨269, true, (70871/500000)⟩, ⟨29, true, (111609/1000000)⟩, ⟨569, true, (290929/1000000)⟩, ⟨156, true, (320339/1000000)⟩, ⟨349, true, (191311/500000)⟩, ⟨258, true, (361067/1000000)⟩, ⟨125, true, (400359/1000000)⟩, ⟨18, true, (5766/15625)⟩, ⟨58, true, (428231/1000000)⟩, ⟨15, true, (170859/500000)⟩, ⟨48, true, (16289/50000)⟩, ⟨13, true, (88171/250000)⟩, ⟨249, true, (705321/1000000)⟩, ⟨148, true, (24123/125000)⟩, ⟨17, true, (77859/500000)⟩, ⟨368, true, (95299/1000000)⟩, ⟨679, true, (19687/200000)⟩, ⟨469, true, (36149/100000)⟩, ⟨16, true, (41671/250000)⟩, ⟨236, true, (126233/1000000)⟩, ⟨245, true, (94463/250000)⟩, ⟨49, true, (203743/500000)⟩, ⟨369, true, (32957/250000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 21, 24, 26, 28, 30, 31, 39, 41, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 11, [15, 19, 3, 50, 26], ⟨279, true, (13161/100000)⟩⟩, ⟨.polynomial 55, [21, 73, 26, 14, 8, 69, 39], ⟨346, true, (7997/62500)⟩⟩, ⟨.polynomial 56, [61, 70, 8, 74, 59, 13, 41], ⟨356, true, (15811/100000)⟩⟩, ⟨.polynomial 57, [60, 11, 21, 12, 5, 67, 39], ⟨168, true, (21887/200000)⟩⟩, ⟨.polynomial 16, [63, 79, 16, 26, 18, 68, 50], ⟨126, true, (447/3125)⟩⟩, ⟨.polynomial 21, [28, 62, 69, 66, 70, 64, 40], ⟨456, true, (95927/500000)⟩⟩, ⟨.polynomial 22, [57, 28, 6, 4, 21, 63, 39], ⟨369, true, (26377/200000)⟩⟩, ⟨.polynomial 24, [84, 12, 31, 71, 11, 1, 39], ⟨56, true, (10017/62500)⟩⟩]
def state39 : List Endpoint := [⟨56, true, (10017/62500)⟩, ⟨369, true, (26377/200000)⟩, ⟨456, true, (95927/500000)⟩, ⟨126, true, (447/3125)⟩, ⟨168, true, (21887/200000)⟩, ⟨356, true, (15811/100000)⟩, ⟨346, true, (7997/62500)⟩, ⟨279, true, (13161/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 25, [85, 56, 23, 78, 12, 62, 50], ⟨257, true, (121731/1000000)⟩⟩, ⟨.polynomial 58, [25, 79, 19, 63, 22, 58, 52], ⟨578, true, (6853/62500)⟩⟩, ⟨.polynomial 59, [63, 27, 21, 62, 23, 59, 54], ⟨178, true, (24523/200000)⟩⟩, ⟨.polynomial 27, [85, 58, 23, 67, 25, 59, 41], ⟨79, true, (130753/1000000)⟩⟩, ⟨.polynomial 28, [85, 83, 10], ⟨34, true, (9811/31250)⟩⟩, ⟨.polynomial 34, [35, 8, 70], ⟨123, true, (362273/1000000)⟩⟩, ⟨.polynomial 36, [79, 78, 8], ⟨245, true, (188927/500000)⟩⟩, ⟨.polynomial 37, [47, 14, 65], ⟨247, false, (130377/200000)⟩⟩]
def state40 : List Endpoint := [⟨247, false, (130377/200000)⟩, ⟨245, true, (188927/500000)⟩, ⟨123, true, (362273/1000000)⟩, ⟨34, true, (9811/31250)⟩, ⟨79, true, (130753/1000000)⟩, ⟨178, true, (24523/200000)⟩, ⟨578, true, (6853/62500)⟩, ⟨257, true, (121731/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 39, [7, 15, 64], ⟨259, true, (346341/1000000)⟩⟩, ⟨.polynomial 60, [66, 7, 6], ⟨158, true, (325263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [63, 75, 39, 91, 31, 78, 34], ⟨468, true, (13989/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [60, 68, 36, 89, 94, 83, 14], ⟨267, true, (100051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 69, 37, 90, 7, 82, 81], ⟨347, true, (98321/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [61, 69, 9, 91, 98, 6, 36], ⟨247, true, (358657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 18, 90, 43, 100, 8, 89], ⟨236, true, (126257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [59, 20, 87, 0, 99, 37, 35], ⟨16, true, (20847/125000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (20847/125000)⟩, ⟨236, true, (126257/1000000)⟩, ⟨247, true, (358657/1000000)⟩, ⟨347, true, (98321/500000)⟩, ⟨267, true, (100051/1000000)⟩, ⟨468, true, (13989/100000)⟩, ⟨158, true, (325263/1000000)⟩, ⟨259, true, (346341/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [59, 81, 19, 1, 2, 3, 76], ⟨467, true, (2389/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 82, 20, 2, 40, 32, 76], ⟨469, true, (361531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [61, 83, 21, 3, 34, 84, 8], ⟨568, true, (35041/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 84, 22, 4, 26, 83, 74], ⟨679, true, (2461/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [62, 22, 92, 93, 43, 11], ⟨269, true, (28349/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 30, 24, 94, 96, 89, 31], ⟨368, true, (47653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [14, 5, 10, 95, 30, 81, 77], ⟨169, true, (7927/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [62, 81, 87, 10, 17, 97, 31], ⟨127, true, (92837/500000)⟩⟩]
def state42 : List Endpoint := [⟨127, true, (92837/500000)⟩, ⟨169, true, (7927/62500)⟩, ⟨368, true, (47653/500000)⟩, ⟨269, true, (28349/200000)⟩, ⟨679, true, (2461/25000)⟩, ⟨568, true, (35041/200000)⟩, ⟨469, true, (361531/1000000)⟩, ⟨467, true, (2389/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨127, true, (92837/500000)⟩, ⟨169, true, (7927/62500)⟩, ⟨368, true, (47653/500000)⟩, ⟨269, true, (28349/200000)⟩, ⟨679, true, (2461/25000)⟩, ⟨568, true, (35041/200000)⟩, ⟨469, true, (361531/1000000)⟩, ⟨467, true, (2389/15625)⟩, ⟨16, true, (20847/125000)⟩, ⟨236, true, (126257/1000000)⟩, ⟨347, true, (98321/500000)⟩, ⟨267, true, (100051/1000000)⟩, ⟨468, true, (13989/100000)⟩, ⟨245, true, (188927/500000)⟩, ⟨257, true, (121731/1000000)⟩, ⟨56, true, (10017/62500)⟩, ⟨369, true, (26377/200000)⟩, ⟨456, true, (95927/500000)⟩, ⟨126, true, (447/3125)⟩, ⟨168, true, (21887/200000)⟩, ⟨129, true, (23107/200000)⟩, ⟨156, true, (320339/1000000)⟩, ⟨15, true, (170859/500000)⟩, ⟨48, true, (16289/50000)⟩, ⟨13, true, (88171/250000)⟩, ⟨249, true, (705321/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 23, 24, 25, 26, 27, 28, 32, 38, 44, 45, 46, 47, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [29, 46, 54, 28, 24, 22, 67], ⟨17, true, (155791/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [30, 47, 55, 29, 56, 22, 2], ⟨167, true, (127849/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [28, 6, 50, 9, 27, 5], ⟨279, true, (4113/31250)⟩⟩, ⟨.polynomial 42, [26, 41], ⟨148, true, (3018/15625)⟩⟩, ⟨.polynomial 43, [15, 8], ⟨249, true, (705341/1000000)⟩⟩, ⟨.polynomial 44, [76, 13, 60], ⟨13, true, (44097/125000)⟩⟩, ⟨.polynomial 45, [75, 72, 18], ⟨48, true, (32589/100000)⟩⟩, ⟨.polynomial 46, [75, 6, 54], ⟨15, true, (341791/1000000)⟩⟩]
def state43 : List Endpoint := [⟨15, true, (341791/1000000)⟩, ⟨48, true, (32589/100000)⟩, ⟨13, true, (44097/125000)⟩, ⟨249, true, (705341/1000000)⟩, ⟨148, true, (3018/15625)⟩, ⟨279, true, (4113/31250)⟩, ⟨167, true, (127849/1000000)⟩, ⟨17, true, (155791/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [23, 74, 13], ⟨58, true, (428477/1000000)⟩⟩, ⟨.polynomial 48, [17, 75, 28], ⟨18, true, (369211/1000000)⟩⟩, ⟨.polynomial 61, [19, 28, 65], ⟨123, true, (362297/1000000)⟩⟩, ⟨.polynomial 49, [25, 11, 58], ⟨125, true, (80081/200000)⟩⟩, ⟨.polynomial 50, [74, 73, 17], ⟨258, true, (72241/200000)⟩⟩, ⟨.polynomial 51, [27, 10, 59], ⟨259, true, (346347/1000000)⟩⟩, ⟨.polynomial 1, [24, 68, 62], ⟨349, true, (191321/500000)⟩⟩, ⟨.polynomial 52, [62, 42, 13], ⟨156, true, (320343/1000000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (320343/1000000)⟩, ⟨349, true, (191321/500000)⟩, ⟨259, true, (346347/1000000)⟩, ⟨258, true, (72241/200000)⟩, ⟨125, true, (80081/200000)⟩, ⟨123, true, (362297/1000000)⟩, ⟨18, true, (369211/1000000)⟩, ⟨58, true, (428477/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 2, [91, 36, 90, 11, 48], ⟨29, true, (1744/15625)⟩⟩, ⟨.polynomial 3, [80, 3, 12, 79, 50], ⟨269, true, (141749/1000000)⟩⟩, ⟨.polynomial 5, [7, 76, 83, 77, 54], ⟨138, true, (22951/200000)⟩⟩, ⟨.polynomial 9, [78, 3, 74, 72, 49], ⟨146, true, (194831/1000000)⟩⟩, ⟨.polynomial 10, [3, 69, 87, 15, 61], ⟨129, true, (5777/50000)⟩⟩, ⟨.polynomial 11, [16, 25, 3, 69, 47], ⟨279, true, (6581/50000)⟩⟩, ⟨.polynomial 55, [28, 92, 38, 15, 7, 88, 59], ⟨346, true, (31999/250000)⟩⟩, ⟨.polynomial 56, [80, 89, 7, 93, 78, 14, 61], ⟨356, true, (158141/1000000)⟩⟩]
def state45 : List Endpoint := [⟨356, true, (158141/1000000)⟩, ⟨346, true, (31999/250000)⟩, ⟨279, true, (6581/50000)⟩, ⟨129, true, (5777/50000)⟩, ⟨146, true, (194831/1000000)⟩, ⟨138, true, (22951/200000)⟩, ⟨269, true, (141749/1000000)⟩, ⟨29, true, (1744/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 57, [79, 11, 26, 12, 5, 86, 59], ⟨168, true, (13683/125000)⟩⟩, ⟨.polynomial 16, [82, 98, 17, 34, 19, 87, 69], ⟨126, true, (143069/1000000)⟩⟩, ⟨.polynomial 25, [101, 72, 21, 94, 9, 78, 67], ⟨257, true, (60867/500000)⟩⟩, ⟨.polynomial 58, [23, 95, 17, 79, 20, 74, 69], ⟨578, true, (54853/500000)⟩⟩, ⟨.polynomial 59, [79, 27, 19, 78, 21, 75, 71], ⟨178, true, (122673/1000000)⟩⟩, ⟨.polynomial 27, [101, 74, 21, 83, 23, 75, 59], ⟨79, true, (130771/1000000)⟩⟩, ⟨.polynomial 28, [101, 99, 7], ⟨34, true, (78499/250000)⟩⟩, ⟨.polynomial 34, [40, 5, 86], ⟨123, true, (181163/500000)⟩⟩]
def state46 : List Endpoint := [⟨123, true, (181163/500000)⟩, ⟨34, true, (78499/250000)⟩, ⟨79, true, (130771/1000000)⟩, ⟨178, true, (122673/1000000)⟩, ⟨578, true, (54853/500000)⟩, ⟨257, true, (60867/500000)⟩, ⟨126, true, (143069/1000000)⟩, ⟨168, true, (13683/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨123, true, (181163/500000)⟩, ⟨34, true, (78499/250000)⟩, ⟨79, true, (130771/1000000)⟩, ⟨178, true, (122673/1000000)⟩, ⟨578, true, (54853/500000)⟩, ⟨257, true, (60867/500000)⟩, ⟨126, true, (143069/1000000)⟩, ⟨168, true, (13683/125000)⟩, ⟨356, true, (158141/1000000)⟩, ⟨279, true, (6581/50000)⟩, ⟨129, true, (5777/50000)⟩, ⟨146, true, (194831/1000000)⟩, ⟨138, true, (22951/200000)⟩, ⟨258, true, (72241/200000)⟩, ⟨15, true, (341791/1000000)⟩, ⟨13, true, (44097/125000)⟩, ⟨249, true, (705341/1000000)⟩, ⟨17, true, (155791/1000000)⟩, ⟨16, true, (20847/125000)⟩, ⟨245, true, (188927/500000)⟩, ⟨456, true, (95927/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨357, true, (9419/62500)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 19, 24, 26, 27, 31, 40, 45, 49, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 76, 77, 78, 79, 80, 81, 82, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 105, 106, 107, 108] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 39, [5, 9, 36], ⟨259, true, (173177/500000)⟩⟩, ⟨.polynomial 60, [38, 5, 4], ⟨158, true, (325379/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [35, 39, 19, 57, 59, 51, 8], ⟨267, true, (20011/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [36, 40, 20, 58, 4, 50, 49], ⟨347, true, (24581/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [36, 40, 6, 59, 63, 23, 20], ⟨247, true, (358663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [36, 12, 58, 23, 65, 5, 57], ⟨236, true, (126263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [35, 14, 55, 0, 64, 21, 20], ⟨16, true, (83401/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [35, 49, 13, 1, 2, 3, 47], ⟨467, true, (152903/1000000)⟩⟩]
def state47 : List Endpoint := [⟨467, true, (152903/1000000)⟩, ⟨16, true, (83401/500000)⟩, ⟨236, true, (126263/1000000)⟩, ⟨247, true, (358663/1000000)⟩, ⟨347, true, (24581/125000)⟩, ⟨267, true, (20011/200000)⟩, ⟨158, true, (325379/1000000)⟩, ⟨259, true, (173177/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [36, 50, 14, 2, 21, 51, 6], ⟨568, true, (175249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [37, 51, 15, 3, 18, 50, 44], ⟨679, true, (98441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [37, 30, 59, 60, 26, 9], ⟨269, true, (567/4000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [37, 22, 17, 61, 63, 56, 23], ⟨368, true, (23827/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [37, 50, 53, 8, 12, 63, 22], ⟨127, true, (46421/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [37, 49, 54, 36, 28, 27, 67], ⟨17, true, (38953/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [35, 4, 52, 6, 30, 3], ⟨279, true, (131621/1000000)⟩⟩, ⟨.polynomial 43, [12, 5], ⟨249, true, (352673/500000)⟩⟩]
def state48 : List Endpoint := [⟨249, true, (352673/500000)⟩, ⟨279, true, (131621/1000000)⟩, ⟨17, true, (38953/250000)⟩, ⟨127, true, (46421/250000)⟩, ⟨368, true, (23827/250000)⟩, ⟨269, true, (567/4000)⟩, ⟨679, true, (98441/1000000)⟩, ⟨568, true, (175249/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨249, true, (352673/500000)⟩, ⟨279, true, (131621/1000000)⟩, ⟨17, true, (38953/250000)⟩, ⟨127, true, (46421/250000)⟩, ⟨368, true, (23827/250000)⟩, ⟨679, true, (98441/1000000)⟩, ⟨568, true, (175249/1000000)⟩, ⟨16, true, (83401/500000)⟩, ⟨236, true, (126263/1000000)⟩, ⟨257, true, (60867/500000)⟩, ⟨126, true, (143069/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 6, 7, 9, 10, 21, 22, 37, 38, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62, 64, 65, 66, 68, 69, 71, 72, 73, 76] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [36, 7, 26], ⟨13, true, (176401/500000)⟩⟩, ⟨.polynomial 46, [36, 3, 23], ⟨15, true, (85453/250000)⟩⟩, ⟨.polynomial 61, [10, 12, 28], ⟨123, true, (90583/250000)⟩⟩, ⟨.polynomial 49, [12, 6, 25], ⟨125, true, (200209/500000)⟩⟩, ⟨.polynomial 50, [35, 34, 10], ⟨258, true, (361249/1000000)⟩⟩, ⟨.polynomial 51, [14, 6, 26], ⟨259, true, (69271/200000)⟩⟩, ⟨.polynomial 3, [38, 0, 6, 37, 19], ⟨269, true, (141751/1000000)⟩⟩, ⟨.polynomial 5, [4, 35, 40, 36, 23], ⟨138, true, (2869/25000)⟩⟩]
def state49 : List Endpoint := [⟨138, true, (2869/25000)⟩, ⟨269, true, (141751/1000000)⟩, ⟨259, true, (69271/200000)⟩, ⟨258, true, (361249/1000000)⟩, ⟨125, true, (200209/500000)⟩, ⟨123, true, (90583/250000)⟩, ⟨15, true, (85453/250000)⟩, ⟨13, true, (176401/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 11, [8, 13, 1, 31, 19], ⟨279, true, (65811/500000)⟩⟩, ⟨.polynomial 57, [35, 4, 13, 5, 1, 40, 24], ⟨168, true, (109473/1000000)⟩⟩, ⟨.polynomial 16, [37, 47, 8, 18, 9, 41, 29], ⟨126, true, (143077/1000000)⟩⟩, ⟨.polynomial 34, [19, 0, 37], ⟨123, true, (18117/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [30, 34, 14, 47, 49, 43, 1], ⟨267, true, (12507/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [30, 3, 47, 20, 51, 1, 46], ⟨236, true, (25253/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [28, 40, 3, 0, 5, 39, 34], ⟨679, true, (49221/500000)⟩⟩, ⟨.polynomial 43, [2, 0], ⟨249, true, (176337/250000)⟩⟩]
def state50 : List Endpoint := [⟨249, true, (176337/250000)⟩, ⟨679, true, (49221/500000)⟩, ⟨236, true, (25253/200000)⟩, ⟨267, true, (12507/125000)⟩, ⟨123, true, (18117/50000)⟩, ⟨126, true, (143077/1000000)⟩, ⟨168, true, (109473/1000000)⟩, ⟨279, true, (65811/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨249, true, (176337/250000)⟩, ⟨679, true, (49221/500000)⟩, ⟨269, true, (141751/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 9, 27, 28, 37, 39, 40] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 53, [4, 5, 1], ⟨569, true, (36367/125000)⟩⟩, ⟨.polynomial 11, [1, 2, 3, 7, 4], ⟨279, true, (16453/125000)⟩⟩]
def state51 : List Endpoint := [⟨279, true, (16453/125000)⟩, ⟨569, true, (36367/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-176337/250000),[])]
def factor1 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-36367/125000),[])]
def factor3 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-16453/125000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨249, true, (176337/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((176337/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (36367/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((36367/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (16453/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((16453/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(220939/500000)), ((545223/1000000),(220/251)), ((441151/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((49779/200000),(161721/250000)), ((17669/31250),(220/251)), ((715409/1000000),1), ((31/251),(275273/500000)), ((31/251),(126291/250000)), ((763953/1000000),1)]

def cutGroup0 : List Cut := [⟨0,13,true,(152761/200000)⟩, ⟨1,13,true,(38197/50000)⟩, ⟨2,12,false,(126291/250000)⟩, ⟨3,8,true,(49779/200000)⟩, ⟨1,13,true,(763953/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppmmpmp.Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact coordinate_bounds p hbox hs hstate51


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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmppmmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
  exact Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmmpmpm
