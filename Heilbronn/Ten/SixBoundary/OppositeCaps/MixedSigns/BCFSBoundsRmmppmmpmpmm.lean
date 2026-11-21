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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppmmpmpm

/-! The scalar contradiction of the BC/FS route BoundsRmmppmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmmpmpmm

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppmmpmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21112724259/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2759693581127/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-316467506441/3921875000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 4 1 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3069037037173/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 5 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 5 7 8 false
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

def seeds : List Endpoint := [⟨589, false, (43416681707/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1317979783063/7843750000000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmmpmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43416681707/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43416681707/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43794402571/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43794402571/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (137526979/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((137526979/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51938619837/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51938619837/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52748404069/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52748404069/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (13082670271/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((13082670271/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6665679427/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6665679427/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133429533/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133429533/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (1317979783063/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-1317979783063/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (113473021/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-113473021/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (6131949493/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-6131949493/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2101204857/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 2 5 false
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
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 0 5 1 7
def clause : Clause := [[(-1,[15, 789]), (-1,[157, 89]), (1,[17, 589]), (-1,[57, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (9,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(1,[346, 89]), (-1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 5 1 0 7 8 9
def clause : Clause := [[(-1,[78, 159]), (-1,[789, 15]), (-1,[89, 157]), (1,[79, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 58, 41], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [51, 45, 36], ⟨349, true, (354029/1000000)⟩⟩, ⟨.polynomial 2, [89, 58, 87, 62, 12], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [68, 63, 67, 64, 11], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [66, 61, 64, 62, 15], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [87, 51, 85, 53, 28], ⟨356, true, (9419/62500)⟩⟩, ⟨.polynomial 6, [73, 55, 71, 57, 21], ⟨138, true, (103017/1000000)⟩⟩, ⟨.polynomial 7, [3, 41, 67, 56, 14], ⟨248, true, (113227/1000000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (113227/1000000)⟩, ⟨138, true, (103017/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨349, true, (354029/1000000)⟩, ⟨245, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 42, 0, 44, 17], ⟨148, true, (3003/15625)⟩⟩, ⟨.polynomial 9, [91, 51, 84, 61, 15], ⟨45, true, (210537/1000000)⟩⟩, ⟨.polynomial 10, [92, 42, 84, 58, 29], ⟨357, true, (9419/62500)⟩⟩, ⟨.polynomial 11, [81, 47, 80, 2, 32], ⟨189, true, (127113/1000000)⟩⟩, ⟨.polynomial 12, [63, 45, 58, 54, 18], ⟨146, true, (173507/1000000)⟩⟩, ⟨.polynomial 13, [10, 49, 82, 73, 33], ⟨129, true, (111489/1000000)⟩⟩, ⟨.polynomial 14, [74, 40, 67, 49, 18], ⟨279, true, (65087/500000)⟩⟩, ⟨.polynomial 15, [41, 5, 49, 89, 50, 88, 33], ⟨478, true, (21659/200000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (21659/200000)⟩, ⟨279, true, (65087/500000)⟩, ⟨129, true, (111489/1000000)⟩, ⟨146, true, (173507/1000000)⟩, ⟨189, true, (127113/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨45, true, (210537/1000000)⟩, ⟨148, true, (3003/15625)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 100, 2, 93, 76, 88, 26], ⟨69, true, (115069/1000000)⟩⟩, ⟨.polynomial 17, [69, 88, 59, 96, 68, 91, 23], ⟨47, true, (74941/500000)⟩⟩, ⟨.polynomial 18, [54, 101, 4, 94, 78, 88, 28], ⟨89, true, (286001/1000000)⟩⟩, ⟨.polynomial 19, [70, 87, 6, 97, 65, 95, 36], ⟨346, true, (27931/250000)⟩⟩, ⟨.polynomial 20, [101, 78, 66, 106, 100, 79, 34], ⟨16, true, (97733/1000000)⟩⟩, ⟨.polynomial 21, [69, 105, 96, 87, 102, 79, 45], ⟨126, true, (11561/100000)⟩⟩, ⟨.polynomial 22, [73, 17, 68, 82, 2, 8, 34], ⟨146, true, (180993/1000000)⟩⟩, ⟨.polynomial 23, [109, 69, 81, 104, 107, 71, 36], ⟨56, true, (138693/1000000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (138693/1000000)⟩, ⟨146, true, (180993/1000000)⟩, ⟨126, true, (11561/100000)⟩, ⟨16, true, (97733/1000000)⟩, ⟨346, true, (27931/250000)⟩, ⟨89, true, (286001/1000000)⟩, ⟨47, true, (74941/500000)⟩, ⟨69, true, (115069/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 17, 92, 75, 100, 70, 47], ⟨468, true, (58767/500000)⟩⟩, ⟨.polynomial 25, [1, 18, 93, 73, 98, 71, 48], ⟨568, true, (135869/1000000)⟩⟩, ⟨.polynomial 26, [25, 72, 84, 77, 88, 74, 39], ⟨456, true, (179729/1000000)⟩⟩, ⟨.polynomial 27, [63, 93, 13, 7, 87, 73, 37], ⟨369, true, (2349/20000)⟩⟩, ⟨.polynomial 28, [20, 0, 62, 94, 88, 73, 36], ⟨346, true, (29603/250000)⟩⟩, ⟨.polynomial 29, [111, 65, 104, 27, 110, 67, 35], ⟨49, true, (313519/1000000)⟩⟩, ⟨.polynomial 30, [117, 60, 0, 88, 27, 3, 39], ⟨56, true, (35811/250000)⟩⟩, ⟨.polynomial 31, [118, 60, 91, 105, 28, 71, 51], ⟨257, true, (14943/125000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (14943/125000)⟩, ⟨56, true, (35811/250000)⟩, ⟨49, true, (313519/1000000)⟩, ⟨346, true, (29603/250000)⟩, ⟨369, true, (2349/20000)⟩, ⟨456, true, (179729/1000000)⟩, ⟨568, true, (135869/1000000)⟩, ⟨468, true, (58767/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [108, 61, 66, 106, 13, 72, 52], ⟨578, true, (23437/250000)⟩⟩, ⟨.polynomial 33, [69, 88, 19, 8, 93, 61, 43], ⟨689, true, (118189/1000000)⟩⟩, ⟨.polynomial 34, [97, 60, 70, 88, 20, 18, 43], ⟨178, true, (77317/500000)⟩⟩, ⟨.polynomial 35, [117, 62, 110, 79, 116, 64, 41], ⟨79, true, (2907/25000)⟩⟩, ⟨.polynomial 36, [111, 62, 68, 17, 110, 24, 36], ⟨17, true, (467/5000)⟩⟩, ⟨.polynomial 37, [117, 114, 8], ⟨34, true, (76103/250000)⟩⟩, ⟨.polynomial 38, [118, 17, 84], ⟨13, true, (283733/1000000)⟩⟩, ⟨.polynomial 39, [116, 107, 14], ⟨48, true, (151767/500000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (151767/500000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨34, true, (76103/250000)⟩, ⟨17, true, (467/5000)⟩, ⟨79, true, (2907/25000)⟩, ⟨178, true, (77317/500000)⟩, ⟨689, true, (118189/1000000)⟩, ⟨578, true, (23437/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨48, true, (151767/500000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨34, true, (76103/250000)⟩, ⟨17, true, (467/5000)⟩, ⟨79, true, (2907/25000)⟩, ⟨178, true, (77317/500000)⟩, ⟨689, true, (118189/1000000)⟩, ⟨578, true, (23437/250000)⟩, ⟨257, true, (14943/125000)⟩, ⟨56, true, (35811/250000)⟩, ⟨346, true, (29603/250000)⟩, ⟨369, true, (2349/20000)⟩, ⟨456, true, (179729/1000000)⟩, ⟨568, true, (135869/1000000)⟩, ⟨146, true, (180993/1000000)⟩, ⟨126, true, (11561/100000)⟩, ⟨16, true, (97733/1000000)⟩, ⟨47, true, (74941/500000)⟩, ⟨69, true, (115069/1000000)⟩, ⟨478, true, (21659/200000)⟩, ⟨279, true, (65087/500000)⟩, ⟨129, true, (111489/1000000)⟩, ⟨189, true, (127113/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨248, true, (113227/1000000)⟩, ⟨138, true, (103017/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨349, true, (354029/1000000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 22, 23, 24, 25, 26, 28, 29, 32, 33, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88, 89, 91, 92, 94, 95, 98, 100, 102, 103, 105, 106, 108, 109, 114, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [17, 4, 60], ⟨49, true, (179581/500000)⟩⟩, ⟨.polynomial 41, [86, 4, 60], ⟨15, true, (1397/5000)⟩⟩, ⟨.polynomial 42, [11, 85, 15], ⟨58, true, (372113/1000000)⟩⟩, ⟨.polynomial 43, [88, 7, 60], ⟨59, true, (7557/25000)⟩⟩, ⟨.polynomial 44, [20, 87, 60], ⟨18, true, (283733/1000000)⟩⟩, ⟨.polynomial 45, [88, 23, 11], ⟨89, true, (163129/500000)⟩⟩, ⟨.polynomial 46, [88, 33, 17], ⟨239, true, (341593/1000000)⟩⟩, ⟨.polynomial 47, [86, 84, 19], ⟨245, true, (365729/1000000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (365729/1000000)⟩, ⟨239, true, (341593/1000000)⟩, ⟨89, true, (163129/500000)⟩, ⟨18, true, (283733/1000000)⟩, ⟨59, true, (7557/25000)⟩, ⟨58, true, (372113/1000000)⟩, ⟨15, true, (1397/5000)⟩, ⟨49, true, (179581/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [47, 28, 68], ⟨247, false, (653321/1000000)⟩⟩, ⟨.polynomial 49, [86, 85, 22], ⟨258, true, (321869/1000000)⟩⟩, ⟨.polynomial 50, [18, 30, 67], ⟨259, true, (171359/500000)⟩⟩, ⟨.polynomial 51, [26, 87, 67], ⟨128, true, (30161/100000)⟩⟩, ⟨.polynomial 52, [88, 39, 18], ⟨289, true, (85583/250000)⟩⟩, ⟨.polynomial 53, [32, 73, 67], ⟨489, true, (58859/200000)⟩⟩, ⟨.polynomial 54, [73, 21, 19], ⟨158, true, (170691/500000)⟩⟩, ⟨.polynomial 55, [109, 6], ⟨27, true, (100821/1000000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (100821/1000000)⟩, ⟨158, true, (170691/500000)⟩, ⟨489, true, (58859/200000)⟩, ⟨289, true, (85583/250000)⟩, ⟨128, true, (30161/100000)⟩, ⟨259, true, (171359/500000)⟩, ⟨258, true, (321869/1000000)⟩, ⟨247, false, (653321/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [14, 49], ⟨16, true, (25681/250000)⟩⟩, ⟨.polynomial 57, [13, 48], ⟨69, true, (25591/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [71, 28, 104, 107, 16, 89, 84], ⟨156, true, (61497/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [72, 29, 105, 108, 104, 42, 84], ⟨567, true, (49747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [71, 89, 3, 109, 14, 87, 42], ⟨689, true, (5227/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 32, 3, 110, 21, 93, 7], ⟨468, true, (72653/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 81, 25, 107, 24, 96, 95], ⟨347, true, (97649/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [71, 82, 26, 108, 110, 93, 48], ⟨378, true, (94411/1000000)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (94411/1000000)⟩, ⟨347, true, (97649/500000)⟩, ⟨468, true, (72653/500000)⟩, ⟨689, true, (5227/40000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (61497/200000)⟩, ⟨69, true, (25591/200000)⟩, ⟨16, true, (25681/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [72, 83, 27, 109, 21, 9], ⟨578, true, (100539/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 82, 29, 110, 119, 17, 103], ⟨247, true, (176379/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [73, 83, 30, 111, 117, 103, 53], ⟨267, true, (49187/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [74, 84, 31, 112, 27, 91, 13], ⟨478, true, (151031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 7, 10, 111, 123, 109, 21], ⟨236, true, (7461/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [72, 55, 106, 0, 121, 30, 27], ⟨16, true, (36527/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [73, 56, 107, 1, 14, 118, 115], ⟨67, true, (117537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [73, 100, 46, 2, 23, 105, 97], ⟨456, true, (185763/1000000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (185763/1000000)⟩, ⟨67, true, (117537/1000000)⟩, ⟨16, true, (36527/250000)⟩, ⟨236, true, (7461/62500)⟩, ⟨478, true, (151031/1000000)⟩, ⟨267, true, (49187/500000)⟩, ⟨247, true, (176379/500000)⟩, ⟨578, true, (100539/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [74, 101, 47, 3, 6, 9, 94], ⟨467, true, (73761/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [75, 102, 48, 4, 111, 62, 94], ⟨469, true, (17531/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [76, 103, 49, 5, 24, 104, 19], ⟨568, true, (2659/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [77, 104, 50, 6, 110, 11, 40], ⟨678, true, (65657/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [78, 105, 51, 7, 56, 104, 91], ⟨679, true, (49119/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [79, 106, 52, 8, 24, 104, 59], ⟨689, true, (134303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [79, 6, 115, 117, 66, 37, 34], ⟨69, true, (2057/12500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [80, 7, 116, 118, 117, 28], ⟨269, true, (139731/1000000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (139731/1000000)⟩, ⟨69, true, (2057/12500)⟩, ⟨689, true, (134303/1000000)⟩, ⟨679, true, (49119/500000)⟩, ⟨678, true, (65657/500000)⟩, ⟨568, true, (2659/15625)⟩, ⟨469, true, (17531/50000)⟩, ⟨467, true, (73761/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨269, true, (139731/1000000)⟩, ⟨69, true, (2057/12500)⟩, ⟨689, true, (134303/1000000)⟩, ⟨679, true, (49119/500000)⟩, ⟨678, true, (65657/500000)⟩, ⟨568, true, (2659/15625)⟩, ⟨469, true, (17531/50000)⟩, ⟨467, true, (73761/500000)⟩, ⟨456, true, (185763/1000000)⟩, ⟨67, true, (117537/1000000)⟩, ⟨16, true, (36527/250000)⟩, ⟨236, true, (7461/62500)⟩, ⟨478, true, (151031/1000000)⟩, ⟨267, true, (49187/500000)⟩, ⟨578, true, (100539/1000000)⟩, ⟨347, true, (97649/500000)⟩, ⟨468, true, (72653/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (61497/200000)⟩, ⟨289, true, (85583/250000)⟩, ⟨128, true, (30161/100000)⟩, ⟨247, false, (653321/1000000)⟩, ⟨18, true, (283733/1000000)⟩, ⟨15, true, (1397/5000)⟩, ⟨49, true, (179581/500000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨34, true, (76103/250000)⟩, ⟨257, true, (14943/125000)⟩, ⟨56, true, (35811/250000)⟩, ⟨369, true, (2349/20000)⟩, ⟨146, true, (180993/1000000)⟩, ⟨126, true, (11561/100000)⟩, ⟨129, true, (111489/1000000)⟩, ⟨248, true, (113227/1000000)⟩, ⟨138, true, (103017/1000000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 27, 28, 31, 35, 38, 39, 41, 42, 48, 49, 51, 54, 55, 61, 64, 65, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [44, 8, 77, 79, 46, 75], ⟨356, false, (533363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [44, 31, 32, 80, 82, 74, 35], ⟨368, true, (47031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [23, 9, 15, 81, 34, 65, 59], ⟨169, true, (125181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [41, 64, 67, 70, 95, 94, 93], ⟨27, true, (69131/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 65, 68, 71, 30, 92, 29], ⟨37, true, (66077/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [42, 61, 67, 17, 38, 47], ⟨247, false, (31341/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [43, 62, 68, 18, 86, 26, 38], ⟨127, true, (93819/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [44, 63, 69, 19, 85, 26], ⟨279, true, (138647/1000000)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (138647/1000000)⟩, ⟨127, true, (93819/500000)⟩, ⟨247, false, (31341/50000)⟩, ⟨37, true, (66077/200000)⟩, ⟨27, true, (69131/500000)⟩, ⟨169, true, (125181/1000000)⟩, ⟨368, true, (47031/500000)⟩, ⟨356, false, (533363/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [43, 64, 67, 22, 31, 30, 91], ⟨17, true, (71947/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [44, 65, 68, 23, 27, 67, 6], ⟨167, true, (126639/1000000)⟩⟩, ⟨.polynomial 58, [102, 54], ⟨25, true, (87459/500000)⟩⟩, ⟨.polynomial 59, [74, 48], ⟨189, true, (87071/500000)⟩⟩, ⟨.polynomial 60, [25, 15], ⟨249, true, (351731/500000)⟩⟩, ⟨.polynomial 61, [100, 23, 83], ⟨13, true, (83027/250000)⟩⟩, ⟨.polynomial 62, [99, 96, 30], ⟨48, true, (165653/500000)⟩⟩, ⟨.polynomial 63, [99, 6, 76], ⟨15, true, (164947/500000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (164947/500000)⟩, ⟨48, true, (165653/500000)⟩, ⟨13, true, (83027/250000)⟩, ⟨249, true, (351731/500000)⟩, ⟨189, true, (87071/500000)⟩, ⟨25, true, (87459/500000)⟩, ⟨167, true, (126639/1000000)⟩, ⟨17, true, (71947/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [44, 98, 21], ⟨58, true, (20321/50000)⟩⟩, ⟨.polynomial 65, [26, 99, 21], ⟨78, true, (341851/1000000)⟩⟩, ⟨.polynomial 66, [29, 18, 47], ⟨239, true, (376557/1000000)⟩⟩, ⟨.polynomial 0, [98, 96, 27], ⟨245, true, (371763/1000000)⟩⟩, ⟨.polynomial 67, [47, 13, 81], ⟨125, true, (200091/500000)⟩⟩, ⟨.polynomial 68, [98, 97, 26], ⟨258, true, (22261/62500)⟩⟩, ⟨.polynomial 69, [49, 14, 81], ⟨259, true, (351191/1000000)⟩⟩, ⟨.polynomial 70, [36, 99, 27], ⟨278, true, (5042/15625)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (5042/15625)⟩, ⟨259, true, (351191/1000000)⟩, ⟨258, true, (22261/62500)⟩, ⟨125, true, (200091/500000)⟩, ⟨245, true, (371763/1000000)⟩, ⟨239, true, (376557/1000000)⟩, ⟨78, true, (341851/1000000)⟩, ⟨58, true, (20321/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [100, 24, 26], ⟨289, true, (183517/500000)⟩⟩, ⟨.polynomial 1, [40, 94, 87], ⟨349, true, (190649/500000)⟩⟩, ⟨.polynomial 72, [38, 88, 82], ⟨489, true, (337031/1000000)⟩⟩, ⟨.polynomial 73, [88, 44, 17], ⟨156, true, (319133/1000000)⟩⟩, ⟨.polynomial 74, [45, 87, 31], ⟨569, true, (72683/250000)⟩⟩, ⟨.polynomial 2, [121, 61, 119, 16, 72], ⟨29, true, (6883/62500)⟩⟩, ⟨.polynomial 3, [111, 17, 11, 63, 71], ⟨234, true, (30821/250000)⟩⟩, ⟨.polynomial 4, [110, 8, 18, 108, 75], ⟨269, true, (35537/250000)⟩⟩]
def state13 : List Endpoint := [⟨269, true, (35537/250000)⟩, ⟨234, true, (30821/250000)⟩, ⟨29, true, (6883/62500)⟩, ⟨569, true, (72683/250000)⟩, ⟨156, true, (319133/1000000)⟩, ⟨489, true, (337031/1000000)⟩, ⟨349, true, (190649/500000)⟩, ⟨289, true, (183517/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨269, true, (35537/250000)⟩, ⟨234, true, (30821/250000)⟩, ⟨29, true, (6883/62500)⟩, ⟨569, true, (72683/250000)⟩, ⟨156, true, (319133/1000000)⟩, ⟨489, true, (337031/1000000)⟩, ⟨349, true, (190649/500000)⟩, ⟨289, true, (183517/500000)⟩, ⟨278, true, (5042/15625)⟩, ⟨258, true, (22261/62500)⟩, ⟨125, true, (200091/500000)⟩, ⟨245, true, (371763/1000000)⟩, ⟨239, true, (376557/1000000)⟩, ⟨78, true, (341851/1000000)⟩, ⟨58, true, (20321/50000)⟩, ⟨15, true, (164947/500000)⟩, ⟨48, true, (165653/500000)⟩, ⟨13, true, (83027/250000)⟩, ⟨249, true, (351731/500000)⟩, ⟨189, true, (87071/500000)⟩, ⟨25, true, (87459/500000)⟩, ⟨17, true, (71947/500000)⟩, ⟨247, false, (31341/50000)⟩, ⟨37, true, (66077/200000)⟩, ⟨27, true, (69131/500000)⟩, ⟨368, true, (47031/500000)⟩, ⟨356, false, (533363/1000000)⟩, ⟨69, true, (2057/12500)⟩, ⟨469, true, (17531/50000)⟩, ⟨16, true, (36527/250000)⟩, ⟨236, true, (7461/62500)⟩, ⟨478, true, (151031/1000000)⟩, ⟨468, true, (72653/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨49, true, (179581/500000)⟩, ⟨369, true, (2349/20000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 30, 31, 33, 38, 42, 43, 44, 48, 49, 56, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [80, 6, 12, 73, 48], ⟨389, true, (10679/100000)⟩⟩, ⟨.polynomial 76, [73, 26, 72, 71, 27], ⟨138, true, (21993/200000)⟩⟩, ⟨.polynomial 7, [3, 7, 20, 75, 43], ⟨248, true, (32439/250000)⟩⟩, ⟨.polynomial 12, [77, 7, 73, 71, 43], ⟨146, true, (194207/1000000)⟩⟩, ⟨.polynomial 13, [6, 67, 86, 22, 57], ⟨129, true, (22967/200000)⟩⟩, ⟨.polynomial 14, [23, 62, 12, 67, 43], ⟨279, true, (143217/1000000)⟩⟩, ⟨.polynomial 17, [81, 27, 74, 29, 80, 89, 46], ⟨47, true, (17341/100000)⟩⟩, ⟨.polynomial 77, [35, 92, 42, 23, 13, 88, 56], ⟨346, true, (61027/500000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (61027/500000)⟩, ⟨47, true, (17341/100000)⟩, ⟨279, true, (143217/1000000)⟩, ⟨129, true, (22967/200000)⟩, ⟨146, true, (194207/1000000)⟩, ⟨248, true, (32439/250000)⟩, ⟨138, true, (21993/200000)⟩, ⟨389, true, (10679/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [80, 89, 12, 93, 78, 22, 58], ⟨356, true, (155267/1000000)⟩⟩, ⟨.polynomial 79, [79, 18, 34, 19, 7, 86, 56], ⟨168, true, (53781/500000)⟩⟩, ⟨.polynomial 21, [82, 98, 25, 40, 27, 87, 66], ⟨126, true, (136573/1000000)⟩⟩, ⟨.polynomial 26, [22, 81, 88, 85, 89, 83, 57], ⟨456, true, (47749/250000)⟩⟩, ⟨.polynomial 27, [75, 42, 7, 4, 30, 82, 56], ⟨369, true, (12863/100000)⟩⟩, ⟨.polynomial 28, [10, 0, 18, 43, 31, 38, 55], ⟨346, true, (140437/1000000)⟩⟩, ⟨.polynomial 80, [97, 19, 27, 79, 28, 76, 67], ⟨578, true, (120551/1000000)⟩⟩, ⟨.polynomial 30, [105, 18, 49, 92, 17, 3, 58], ⟨56, true, (3093/20000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (3093/20000)⟩, ⟨578, true, (120551/1000000)⟩, ⟨346, true, (140437/1000000)⟩, ⟨369, true, (12863/100000)⟩, ⟨456, true, (47749/250000)⟩, ⟨126, true, (136573/1000000)⟩, ⟨168, true, (53781/500000)⟩, ⟨356, true, (155267/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [106, 75, 34, 99, 18, 83, 69], ⟨257, true, (1517/12500)⟩⟩, ⟨.polynomial 33, [80, 93, 12, 49, 35, 7, 61], ⟨689, true, (16871/125000)⟩⟩, ⟨.polynomial 34, [97, 75, 81, 26, 13, 49, 61], ⟨178, true, (174553/1000000)⟩⟩, ⟨.polynomial 35, [106, 77, 34, 88, 36, 78, 59], ⟨79, true, (25463/200000)⟩⟩, ⟨.polynomial 37, [106, 104, 6], ⟨34, true, (326437/1000000)⟩⟩, ⟨.polynomial 81, [107, 48, 8], ⟨39, true, (38619/100000)⟩⟩, ⟨.polynomial 40, [15, 2, 84], ⟨49, true, (15749/40000)⟩⟩, ⟨.polynomial 43, [106, 3, 82], ⟨59, true, (62663/200000)⟩⟩]
def state16 : List Endpoint := [⟨59, true, (62663/200000)⟩, ⟨49, true, (15749/40000)⟩, ⟨39, true, (38619/100000)⟩, ⟨34, true, (326437/1000000)⟩, ⟨79, true, (25463/200000)⟩, ⟨178, true, (174553/1000000)⟩, ⟨689, true, (16871/125000)⟩, ⟨257, true, (1517/12500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [53, 105, 14], ⟨18, true, (34667/100000)⟩⟩, ⟨.polynomial 82, [55, 14, 95], ⟨123, true, (348949/1000000)⟩⟩, ⟨.polynomial 47, [104, 103, 14], ⟨245, true, (94249/250000)⟩⟩, ⟨.polynomial 50, [10, 21, 86], ⟨259, true, (357577/1000000)⟩⟩, ⟨.polynomial 51, [17, 104, 18], ⟨128, true, (67427/200000)⟩⟩, ⟨.polynomial 52, [105, 29, 11], ⟨289, true, (92529/250000)⟩⟩, ⟨.polynomial 54, [91, 15, 11], ⟨158, true, (48513/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [85, 18, 58, 117, 47, 104, 36], ⟨468, true, (6289/40000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (6289/40000)⟩, ⟨158, true, (48513/125000)⟩, ⟨289, true, (92529/250000)⟩, ⟨128, true, (67427/200000)⟩, ⟨259, true, (357577/1000000)⟩, ⟨245, true, (94249/250000)⟩, ⟨123, true, (348949/1000000)⟩, ⟨18, true, (34667/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [85, 94, 12, 25, 117, 105, 31], ⟨378, true, (5991/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [85, 94, 54, 116, 12, 108, 107], ⟨347, true, (198401/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [85, 93, 14, 117, 124, 7, 52], ⟨247, true, (71543/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [86, 94, 15, 118, 123, 112, 35], ⟨267, true, (3997/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [87, 95, 16, 119, 52, 102, 41], ⟨478, true, (80483/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [87, 27, 118, 66, 128, 11, 117], ⟨236, true, (124611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [85, 29, 115, 0, 127, 55, 53], ⟨16, true, (32347/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [86, 30, 116, 1, 63, 62, 122], ⟨67, true, (32913/250000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (32913/250000)⟩, ⟨16, true, (32347/200000)⟩, ⟨236, true, (124611/1000000)⟩, ⟨478, true, (80483/500000)⟩, ⟨267, true, (3997/40000)⟩, ⟨247, true, (71543/200000)⟩, ⟨347, true, (198401/1000000)⟩, ⟨378, true, (5991/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [87, 31, 117, 2, 42, 18, 16], ⟨69, true, (22231/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [87, 111, 30, 3, 6, 7, 105], ⟨467, true, (9507/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [88, 112, 31, 4, 51, 113, 11], ⟨568, true, (92901/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [89, 113, 32, 5, 51, 10, 24], ⟨678, true, (142677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [90, 114, 33, 6, 38, 113, 102], ⟨679, true, (25019/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [91, 115, 34, 7, 15, 44, 64], ⟨689, true, (39153/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [91, 34, 123, 124, 64, 18], ⟨269, true, (143009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [91, 43, 36, 125, 127, 120, 45], ⟨368, true, (237/2500)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (237/2500)⟩, ⟨269, true, (143009/1000000)⟩, ⟨689, true, (39153/250000)⟩, ⟨679, true, (25019/250000)⟩, ⟨678, true, (142677/1000000)⟩, ⟨568, true, (92901/500000)⟩, ⟨467, true, (9507/62500)⟩, ⟨69, true, (22231/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨368, true, (237/2500)⟩, ⟨269, true, (143009/1000000)⟩, ⟨689, true, (39153/250000)⟩, ⟨679, true, (25019/250000)⟩, ⟨678, true, (142677/1000000)⟩, ⟨568, true, (92901/500000)⟩, ⟨467, true, (9507/62500)⟩, ⟨69, true, (22231/125000)⟩, ⟨67, true, (32913/250000)⟩, ⟨16, true, (32347/200000)⟩, ⟨236, true, (124611/1000000)⟩, ⟨478, true, (80483/500000)⟩, ⟨267, true, (3997/40000)⟩, ⟨247, true, (71543/200000)⟩, ⟨347, true, (198401/1000000)⟩, ⟨468, true, (6289/40000)⟩, ⟨289, true, (92529/250000)⟩, ⟨128, true, (67427/200000)⟩, ⟨245, true, (94249/250000)⟩, ⟨18, true, (34667/100000)⟩, ⟨49, true, (15749/40000)⟩, ⟨34, true, (326437/1000000)⟩, ⟨257, true, (1517/12500)⟩, ⟨56, true, (3093/20000)⟩, ⟨578, true, (120551/1000000)⟩, ⟨346, true, (140437/1000000)⟩, ⟨369, true, (12863/100000)⟩, ⟨126, true, (136573/1000000)⟩, ⟨168, true, (53781/500000)⟩, ⟨279, true, (143217/1000000)⟩, ⟨129, true, (22967/200000)⟩, ⟨248, true, (32439/250000)⟩, ⟨389, true, (10679/100000)⟩, ⟨156, true, (319133/1000000)⟩, ⟨15, true, (164947/500000)⟩, ⟨13, true, (83027/250000)⟩, ⟨249, true, (351731/500000)⟩, ⟨25, true, (87459/500000)⟩, ⟨247, false, (31341/50000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 37, 38, 42, 43, 45, 47, 52, 63, 65, 66, 68, 70, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [38, 6, 12, 81, 30, 66, 61], ⟨169, true, (2559/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [48, 66, 30, 14, 84, 77, 33], ⟨378, true, (98627/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [45, 66, 69, 72, 95, 39, 94], ⟨27, true, (69237/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [46, 67, 70, 73, 24, 93, 38], ⟨37, true, (363293/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [46, 64, 69, 15, 35, 51], ⟨247, false, (624609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [47, 65, 70, 16, 87, 22, 35], ⟨127, true, (97421/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [48, 66, 71, 17, 42, 22], ⟨279, true, (14363/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [47, 67, 69, 31, 41, 26, 92], ⟨17, true, (159201/1000000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (159201/1000000)⟩, ⟨279, true, (14363/100000)⟩, ⟨127, true, (97421/500000)⟩, ⟨247, false, (624609/1000000)⟩, ⟨37, true, (363293/1000000)⟩, ⟨27, true, (69237/500000)⟩, ⟨378, true, (98627/1000000)⟩, ⟨169, true, (2559/20000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 68, 70, 32, 41, 36, 7], ⟨167, true, (873/6250)⟩⟩, ⟨.polynomial 60, [21, 12], ⟨249, true, (706851/1000000)⟩⟩, ⟨.polynomial 61, [99, 19, 83], ⟨13, true, (69547/200000)⟩⟩, ⟨.polynomial 62, [98, 95, 26], ⟨48, true, (13729/40000)⟩⟩, ⟨.polynomial 63, [98, 4, 76], ⟨15, true, (345201/1000000)⟩⟩, ⟨.polynomial 64, [36, 97, 18], ⟨58, true, (108363/250000)⟩⟩, ⟨.polynomial 65, [22, 98, 18], ⟨78, true, (367329/1000000)⟩⟩, ⟨.polynomial 83, [99, 22, 17], ⟨89, true, (21373/50000)⟩⟩]
def state21 : List Endpoint := [⟨89, true, (21373/50000)⟩, ⟨78, true, (367329/1000000)⟩, ⟨58, true, (108363/250000)⟩, ⟨15, true, (345201/1000000)⟩, ⟨48, true, (13729/40000)⟩, ⟨13, true, (69547/200000)⟩, ⟨249, true, (706851/1000000)⟩, ⟨167, true, (873/6250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 84, [26, 43, 89], ⟨123, true, (44273/125000)⟩⟩, ⟨.polynomial 66, [27, 18, 43], ⟨239, true, (317/800)⟩⟩, ⟨.polynomial 67, [40, 12, 82], ⟨125, true, (204601/500000)⟩⟩, ⟨.polynomial 68, [99, 98, 24], ⟨258, true, (185901/500000)⟩⟩, ⟨.polynomial 69, [42, 13, 82], ⟨259, true, (35799/100000)⟩⟩, ⟨.polynomial 70, [33, 100, 25], ⟨278, true, (167801/500000)⟩⟩, ⟨.polynomial 71, [101, 23, 24], ⟨289, true, (392621/1000000)⟩⟩, ⟨.polynomial 1, [37, 95, 88], ⟨349, true, (384401/1000000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (384401/1000000)⟩, ⟨289, true, (392621/1000000)⟩, ⟨278, true, (167801/500000)⟩, ⟨259, true, (35799/100000)⟩, ⟨258, true, (185901/500000)⟩, ⟨125, true, (204601/500000)⟩, ⟨239, true, (317/800)⟩, ⟨123, true, (44273/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [35, 89, 84], ⟨489, true, (173483/500000)⟩⟩, ⟨.polynomial 73, [89, 64, 16], ⟨156, true, (166087/500000)⟩⟩, ⟨.polynomial 74, [65, 88, 29], ⟨569, true, (29257/100000)⟩⟩, ⟨.polynomial 2, [120, 57, 119, 17, 75], ⟨29, true, (111553/1000000)⟩⟩, ⟨.polynomial 3, [111, 18, 10, 59, 74], ⟨234, true, (6683/50000)⟩⟩, ⟨.polynomial 4, [110, 8, 19, 109, 78], ⟨269, true, (71761/500000)⟩⟩, ⟨.polynomial 6, [13, 106, 113, 107, 82], ⟨138, true, (28403/250000)⟩⟩, ⟨.polynomial 75, [114, 7, 13, 107, 83], ⟨389, true, (55001/500000)⟩⟩]
def state23 : List Endpoint := [⟨389, true, (55001/500000)⟩, ⟨138, true, (28403/250000)⟩, ⟨269, true, (71761/500000)⟩, ⟨234, true, (6683/50000)⟩, ⟨29, true, (111553/1000000)⟩, ⟨569, true, (29257/100000)⟩, ⟨156, true, (166087/500000)⟩, ⟨489, true, (173483/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨389, true, (55001/500000)⟩, ⟨138, true, (28403/250000)⟩, ⟨269, true, (71761/500000)⟩, ⟨234, true, (6683/50000)⟩, ⟨29, true, (111553/1000000)⟩, ⟨569, true, (29257/100000)⟩, ⟨156, true, (166087/500000)⟩, ⟨489, true, (173483/500000)⟩, ⟨289, true, (392621/1000000)⟩, ⟨278, true, (167801/500000)⟩, ⟨258, true, (185901/500000)⟩, ⟨125, true, (204601/500000)⟩, ⟨89, true, (21373/50000)⟩, ⟨78, true, (367329/1000000)⟩, ⟨58, true, (108363/250000)⟩, ⟨15, true, (345201/1000000)⟩, ⟨48, true, (13729/40000)⟩, ⟨13, true, (69547/200000)⟩, ⟨249, true, (706851/1000000)⟩, ⟨17, true, (159201/1000000)⟩, ⟨247, false, (624609/1000000)⟩, ⟨37, true, (363293/1000000)⟩, ⟨27, true, (69237/500000)⟩, ⟨378, true, (98627/1000000)⟩, ⟨368, true, (237/2500)⟩, ⟨689, true, (39153/250000)⟩, ⟨69, true, (22231/125000)⟩, ⟨16, true, (32347/200000)⟩, ⟨236, true, (124611/1000000)⟩, ⟨478, true, (80483/500000)⟩, ⟨245, true, (94249/250000)⟩, ⟨49, true, (15749/40000)⟩, ⟨346, true, (140437/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 29, 30, 32, 34, 39, 41, 42, 43, 50, 52, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 7, [3, 7, 18, 70, 39], ⟨248, true, (135991/1000000)⟩⟩, ⟨.polynomial 12, [72, 7, 68, 66, 39], ⟨146, true, (100467/500000)⟩⟩, ⟨.polynomial 13, [6, 62, 81, 20, 52], ⟨129, true, (57843/500000)⟩⟩, ⟨.polynomial 85, [82, 10, 15, 63, 53], ⟨189, true, (180981/1000000)⟩⟩, ⟨.polynomial 14, [22, 58, 12, 63, 40], ⟨279, true, (73547/500000)⟩⟩, ⟨.polynomial 17, [77, 24, 70, 26, 76, 85, 43], ⟨47, true, (93021/500000)⟩⟩, ⟨.polynomial 78, [75, 84, 12, 88, 73, 20, 53], ⟨356, true, (20027/125000)⟩⟩, ⟨.polynomial 79, [74, 17, 31, 18, 8, 81, 52], ⟨168, true, (11147/100000)⟩⟩]
def state24 : List Endpoint := [⟨168, true, (11147/100000)⟩, ⟨356, true, (20027/125000)⟩, ⟨47, true, (93021/500000)⟩, ⟨279, true, (73547/500000)⟩, ⟨189, true, (180981/1000000)⟩, ⟨129, true, (57843/500000)⟩, ⟨146, true, (100467/500000)⟩, ⟨248, true, (135991/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 21, [77, 93, 23, 36, 25, 82, 61], ⟨126, true, (142377/1000000)⟩⟩, ⟨.polynomial 26, [39, 76, 83, 80, 84, 78, 53], ⟨456, true, (95867/500000)⟩⟩, ⟨.polynomial 27, [70, 38, 7, 42, 28, 77, 52], ⟨369, true, (133201/1000000)⟩⟩, ⟨.polynomial 28, [10, 0, 18, 39, 29, 35, 51], ⟨346, true, (73223/500000)⟩⟩, ⟨.polynomial 80, [92, 19, 25, 74, 26, 71, 62], ⟨578, true, (127487/1000000)⟩⟩, ⟨.polynomial 30, [100, 18, 44, 87, 17, 3, 54], ⟨56, true, (159307/1000000)⟩⟩, ⟨.polynomial 31, [101, 70, 32, 94, 18, 78, 64], ⟨257, true, (24379/200000)⟩⟩, ⟨.polynomial 34, [91, 69, 75, 24, 12, 44, 56], ⟨178, true, (90061/500000)⟩⟩]
def state25 : List Endpoint := [⟨178, true, (90061/500000)⟩, ⟨257, true, (24379/200000)⟩, ⟨56, true, (159307/1000000)⟩, ⟨578, true, (127487/1000000)⟩, ⟨346, true, (73223/500000)⟩, ⟨369, true, (133201/1000000)⟩, ⟨456, true, (95867/500000)⟩, ⟨126, true, (142377/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [100, 71, 31, 82, 33, 72, 54], ⟨79, true, (65299/500000)⟩⟩, ⟨.polynomial 37, [100, 98, 5], ⟨34, true, (166223/500000)⟩⟩, ⟨.polynomial 81, [101, 44, 7], ⟨39, true, (404049/1000000)⟩⟩, ⟨.polynomial 40, [13, 2, 78], ⟨49, true, (10241/25000)⟩⟩, ⟨.polynomial 43, [100, 3, 76], ⟨59, true, (158299/500000)⟩⟩, ⟨.polynomial 44, [48, 99, 13], ⟨18, true, (73241/200000)⟩⟩, ⟨.polynomial 82, [50, 13, 89], ⟨123, true, (89997/250000)⟩⟩, ⟨.polynomial 47, [98, 97, 13], ⟨245, true, (188867/500000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (188867/500000)⟩, ⟨123, true, (89997/250000)⟩, ⟨18, true, (73241/200000)⟩, ⟨59, true, (158299/500000)⟩, ⟨49, true, (10241/25000)⟩, ⟨39, true, (404049/1000000)⟩, ⟨34, true, (166223/500000)⟩, ⟨79, true, (65299/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 50, [9, 19, 80], ⟨259, true, (361989/1000000)⟩⟩, ⟨.polynomial 51, [16, 98, 17], ⟨128, true, (346847/1000000)⟩⟩, ⟨.polynomial 52, [99, 28, 51], ⟨289, true, (196567/500000)⟩⟩, ⟨.polynomial 54, [85, 14, 11], ⟨158, true, (400609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 95, 55, 111, 41, 51, 12], ⟨678, true, (147973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 96, 56, 112, 41, 29, 25], ⟨689, true, (164737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [81, 19, 56, 113, 46, 100, 37], ⟨468, true, (161561/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [80, 89, 50, 111, 13, 103, 102], ⟨347, true, (12453/62500)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (12453/62500)⟩, ⟨468, true, (161561/1000000)⟩, ⟨689, true, (164737/1000000)⟩, ⟨678, true, (147973/1000000)⟩, ⟨158, true, (400609/1000000)⟩, ⟨289, true, (196567/500000)⟩, ⟨128, true, (346847/1000000)⟩, ⟨259, true, (361989/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [80, 88, 15, 112, 119, 8, 50], ⟨247, true, (179413/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [81, 89, 16, 113, 118, 107, 35], ⟨267, true, (100119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [82, 90, 17, 114, 50, 97, 41], ⟨478, true, (82023/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [82, 27, 113, 62, 123, 12, 112], ⟨236, true, (5039/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [81, 29, 110, 0, 122, 53, 51], ⟨16, true, (33331/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [82, 30, 111, 1, 59, 58, 117], ⟨67, true, (68029/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [83, 31, 112, 2, 42, 19, 17], ⟨69, true, (90991/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [83, 106, 30, 3, 6, 7, 100], ⟨467, true, (76689/500000)⟩⟩]
def state28 : List Endpoint := [⟨467, true, (76689/500000)⟩, ⟨69, true, (90991/500000)⟩, ⟨67, true, (68029/500000)⟩, ⟨16, true, (33331/200000)⟩, ⟨236, true, (5039/40000)⟩, ⟨478, true, (82023/500000)⟩, ⟨267, true, (100119/1000000)⟩, ⟨247, true, (179413/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨467, true, (76689/500000)⟩, ⟨69, true, (90991/500000)⟩, ⟨67, true, (68029/500000)⟩, ⟨16, true, (33331/200000)⟩, ⟨236, true, (5039/40000)⟩, ⟨478, true, (82023/500000)⟩, ⟨267, true, (100119/1000000)⟩, ⟨247, true, (179413/500000)⟩, ⟨347, true, (12453/62500)⟩, ⟨468, true, (161561/1000000)⟩, ⟨689, true, (164737/1000000)⟩, ⟨678, true, (147973/1000000)⟩, ⟨158, true, (400609/1000000)⟩, ⟨289, true, (196567/500000)⟩, ⟨128, true, (346847/1000000)⟩, ⟨259, true, (361989/1000000)⟩, ⟨245, true, (188867/500000)⟩, ⟨18, true, (73241/200000)⟩, ⟨49, true, (10241/25000)⟩, ⟨34, true, (166223/500000)⟩, ⟨257, true, (24379/200000)⟩, ⟨56, true, (159307/1000000)⟩, ⟨578, true, (127487/1000000)⟩, ⟨346, true, (73223/500000)⟩, ⟨369, true, (133201/1000000)⟩, ⟨456, true, (95867/500000)⟩, ⟨126, true, (142377/1000000)⟩, ⟨168, true, (11147/100000)⟩, ⟨279, true, (73547/500000)⟩, ⟨129, true, (57843/500000)⟩, ⟨146, true, (100467/500000)⟩, ⟨248, true, (135991/1000000)⟩, ⟨389, true, (55001/500000)⟩, ⟨138, true, (28403/250000)⟩, ⟨156, true, (166087/500000)⟩, ⟨258, true, (185901/500000)⟩, ⟨15, true, (345201/1000000)⟩, ⟨13, true, (69547/200000)⟩, ⟨249, true, (706851/1000000)⟩, ⟨247, false, (624609/1000000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 25, 26, 27, 28, 29, 30, 31, 32, 35, 37, 38, 39, 40, 41, 46, 50, 55, 57, 58, 60, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 75, 26, 4, 35, 76, 12], ⟨568, true, (191/1000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 76, 27, 5, 29, 75, 64], ⟨679, true, (50311/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [53, 27, 84, 85, 40, 17], ⟨269, true, (144061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 33, 29, 86, 88, 81, 36], ⟨368, true, (95187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [43, 4, 10, 87, 33, 72, 67], ⟨169, true, (2006/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 72, 33, 12, 90, 83, 37], ⟨378, true, (2499/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 72, 75, 78, 25, 98, 43], ⟨37, true, (73983/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [51, 69, 74, 12, 38, 56], ⟨247, false, (24951/40000)⟩⟩]
def state29 : List Endpoint := [⟨247, false, (24951/40000)⟩, ⟨37, true, (73983/200000)⟩, ⟨378, true, (2499/25000)⟩, ⟨169, true, (2006/15625)⟩, ⟨368, true, (95187/1000000)⟩, ⟨269, true, (144061/1000000)⟩, ⟨679, true, (50311/500000)⟩, ⟨568, true, (191/1000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [52, 70, 75, 13, 92, 22, 37], ⟨127, true, (49191/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [53, 71, 76, 14, 47, 22], ⟨279, true, (73581/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [52, 72, 74, 32, 46, 27, 97], ⟨17, true, (163903/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [53, 73, 75, 33, 45, 38, 6], ⟨167, true, (144383/1000000)⟩⟩, ⟨.polynomial 60, [18, 10], ⟨249, true, (707591/1000000)⟩⟩, ⟨.polynomial 61, [104, 16, 88], ⟨13, true, (70531/200000)⟩⟩, ⟨.polynomial 62, [103, 100, 23], ⟨48, true, (347561/1000000)⟩⟩, ⟨.polynomial 63, [103, 4, 81], ⟨15, true, (349903/1000000)⟩⟩]
def state30 : List Endpoint := [⟨15, true, (349903/1000000)⟩, ⟨48, true, (347561/1000000)⟩, ⟨13, true, (70531/200000)⟩, ⟨249, true, (707591/1000000)⟩, ⟨167, true, (144383/1000000)⟩, ⟨17, true, (163903/1000000)⟩, ⟨279, true, (73581/500000)⟩, ⟨127, true, (49191/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [37, 102, 15], ⟨58, true, (443307/1000000)⟩⟩, ⟨.polynomial 65, [19, 103, 28], ⟨78, true, (377031/1000000)⟩⟩, ⟨.polynomial 83, [104, 19, 28], ⟨89, true, (439719/1000000)⟩⟩, ⟨.polynomial 84, [23, 45, 94], ⟨123, true, (45169/125000)⟩⟩, ⟨.polynomial 66, [24, 17, 44], ⟨239, true, (403237/1000000)⟩⟩, ⟨.polynomial 67, [41, 12, 87], ⟨125, true, (411659/1000000)⟩⟩, ⟨.polynomial 68, [104, 103, 21], ⟨258, true, (377/1000)⟩⟩, ⟨.polynomial 69, [43, 13, 87], ⟨259, true, (362057/1000000)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (362057/1000000)⟩, ⟨258, true, (377/1000)⟩, ⟨125, true, (411659/1000000)⟩, ⟨239, true, (403237/1000000)⟩, ⟨123, true, (45169/125000)⟩, ⟨89, true, (439719/1000000)⟩, ⟨78, true, (377031/1000000)⟩, ⟨58, true, (443307/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [30, 105, 35], ⟨278, true, (85273/250000)⟩⟩, ⟨.polynomial 71, [106, 22, 35], ⟨289, true, (200899/500000)⟩⟩, ⟨.polynomial 1, [34, 100, 93], ⟨349, true, (12039/31250)⟩⟩, ⟨.polynomial 72, [32, 94, 89], ⟨489, true, (175023/500000)⟩⟩, ⟨.polynomial 73, [94, 69, 16], ⟨156, true, (336877/1000000)⟩⟩, ⟨.polynomial 74, [70, 93, 27], ⟨569, true, (73279/250000)⟩⟩, ⟨.polynomial 2, [125, 59, 124, 17, 80], ⟨29, true, (111903/1000000)⟩⟩, ⟨.polynomial 3, [116, 18, 10, 62, 79], ⟨234, true, (68821/500000)⟩⟩]
def state32 : List Endpoint := [⟨234, true, (68821/500000)⟩, ⟨29, true, (111903/1000000)⟩, ⟨569, true, (73279/250000)⟩, ⟨156, true, (336877/1000000)⟩, ⟨489, true, (175023/500000)⟩, ⟨349, true, (12039/31250)⟩, ⟨289, true, (200899/500000)⟩, ⟨278, true, (85273/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨234, true, (68821/500000)⟩, ⟨29, true, (111903/1000000)⟩, ⟨569, true, (73279/250000)⟩, ⟨156, true, (336877/1000000)⟩, ⟨489, true, (175023/500000)⟩, ⟨349, true, (12039/31250)⟩, ⟨289, true, (200899/500000)⟩, ⟨278, true, (85273/250000)⟩, ⟨259, true, (362057/1000000)⟩, ⟨258, true, (377/1000)⟩, ⟨125, true, (411659/1000000)⟩, ⟨239, true, (403237/1000000)⟩, ⟨123, true, (45169/125000)⟩, ⟨89, true, (439719/1000000)⟩, ⟨78, true, (377031/1000000)⟩, ⟨58, true, (443307/1000000)⟩, ⟨15, true, (349903/1000000)⟩, ⟨48, true, (347561/1000000)⟩, ⟨13, true, (70531/200000)⟩, ⟨249, true, (707591/1000000)⟩, ⟨17, true, (163903/1000000)⟩, ⟨247, false, (24951/40000)⟩, ⟨37, true, (73983/200000)⟩, ⟨378, true, (2499/25000)⟩, ⟨368, true, (95187/1000000)⟩, ⟨69, true, (90991/500000)⟩, ⟨16, true, (33331/200000)⟩, ⟨236, true, (5039/40000)⟩, ⟨478, true, (82023/500000)⟩, ⟨245, true, (188867/500000)⟩, ⟨49, true, (10241/25000)⟩, ⟨346, true, (73223/500000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 28, 33, 35, 36, 37, 48, 50, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 4, [75, 8, 19, 74, 43], ⟨269, true, (144169/1000000)⟩⟩, ⟨.polynomial 6, [13, 71, 78, 72, 47], ⟨138, true, (57311/500000)⟩⟩, ⟨.polynomial 75, [79, 7, 13, 72, 48], ⟨389, true, (55553/500000)⟩⟩, ⟨.polynomial 7, [3, 7, 22, 73, 42], ⟨248, true, (27653/200000)⟩⟩, ⟨.polynomial 12, [75, 7, 71, 69, 42], ⟨146, true, (203359/1000000)⟩⟩, ⟨.polynomial 13, [6, 65, 84, 24, 55], ⟨129, true, (23177/200000)⟩⟩, ⟨.polynomial 85, [85, 10, 19, 66, 56], ⟨189, true, (2897/15625)⟩⟩, ⟨.polynomial 14, [26, 61, 13, 66, 43], ⟨279, true, (148421/1000000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (148421/1000000)⟩, ⟨189, true, (2897/15625)⟩, ⟨129, true, (23177/200000)⟩, ⟨146, true, (203359/1000000)⟩, ⟨248, true, (27653/200000)⟩, ⟨389, true, (55553/500000)⟩, ⟨138, true, (57311/500000)⟩, ⟨269, true, (144169/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 17, [80, 28, 73, 30, 79, 88, 46], ⟨47, true, (47203/250000)⟩⟩, ⟨.polynomial 78, [78, 87, 12, 91, 76, 24, 56], ⟨356, true, (81007/500000)⟩⟩, ⟨.polynomial 79, [77, 19, 34, 20, 8, 84, 55], ⟨168, true, (56379/500000)⟩⟩, ⟨.polynomial 21, [80, 96, 27, 38, 29, 85, 64], ⟨126, true, (9007/62500)⟩⟩, ⟨.polynomial 26, [41, 79, 86, 83, 87, 81, 56], ⟨456, true, (95919/500000)⟩⟩, ⟨.polynomial 27, [73, 40, 7, 44, 32, 80, 55], ⟨369, true, (6727/50000)⟩⟩, ⟨.polynomial 28, [10, 0, 18, 41, 33, 38, 54], ⟨346, true, (74189/500000)⟩⟩, ⟨.polynomial 80, [95, 19, 29, 77, 30, 74, 65], ⟨578, true, (130001/1000000)⟩⟩]
def state34 : List Endpoint := [⟨578, true, (130001/1000000)⟩, ⟨346, true, (74189/500000)⟩, ⟨369, true, (6727/50000)⟩, ⟨456, true, (95919/500000)⟩, ⟨126, true, (9007/62500)⟩, ⟨168, true, (56379/500000)⟩, ⟨356, true, (81007/500000)⟩, ⟨47, true, (47203/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 30, [103, 18, 46, 90, 17, 3, 57], ⟨56, true, (161259/1000000)⟩⟩, ⟨.polynomial 31, [104, 73, 36, 97, 18, 81, 67], ⟨257, true, (3813/31250)⟩⟩, ⟨.polynomial 34, [94, 72, 78, 25, 12, 46, 59], ⟨178, true, (182313/1000000)⟩⟩, ⟨.polynomial 35, [103, 74, 35, 85, 37, 75, 57], ⟨79, true, (131619/1000000)⟩⟩, ⟨.polynomial 37, [103, 101, 5], ⟨34, true, (167189/500000)⟩⟩, ⟨.polynomial 81, [104, 46, 7], ⟨39, true, (204761/500000)⟩⟩, ⟨.polynomial 40, [13, 2, 81], ⟨49, true, (413431/1000000)⟩⟩, ⟨.polynomial 43, [103, 3, 79], ⟨59, true, (317619/1000000)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (317619/1000000)⟩, ⟨49, true, (413431/1000000)⟩, ⟨39, true, (204761/500000)⟩, ⟨34, true, (167189/500000)⟩, ⟨79, true, (131619/1000000)⟩, ⟨178, true, (182313/1000000)⟩, ⟨257, true, (3813/31250)⟩, ⟨56, true, (161259/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [50, 102, 13], ⟨18, true, (372413/1000000)⟩⟩, ⟨.polynomial 82, [52, 13, 92], ⟨123, true, (363087/1000000)⟩⟩, ⟨.polynomial 47, [101, 100, 13], ⟨245, true, (188919/500000)⟩⟩, ⟨.polynomial 50, [9, 19, 83], ⟨259, true, (363437/1000000)⟩⟩, ⟨.polynomial 51, [16, 101, 17], ⟨128, true, (34987/100000)⟩⟩, ⟨.polynomial 54, [87, 13, 10], ⟨158, true, (202657/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 97, 56, 113, 44, 53, 11], ⟨678, true, (75303/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 98, 57, 114, 44, 28, 24], ⟨689, true, (167881/1000000)⟩⟩]
def state36 : List Endpoint := [⟨689, true, (167881/1000000)⟩, ⟨678, true, (75303/500000)⟩, ⟨158, true, (202657/500000)⟩, ⟨128, true, (34987/100000)⟩, ⟨259, true, (363437/1000000)⟩, ⟨245, true, (188919/500000)⟩, ⟨123, true, (363087/1000000)⟩, ⟨18, true, (372413/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 18, 57, 115, 49, 102, 36], ⟨468, true, (163011/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [82, 91, 53, 113, 12, 105, 104], ⟨347, true, (1247/6250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [82, 90, 14, 114, 121, 7, 53], ⟨247, true, (5611/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [83, 91, 15, 115, 120, 109, 34], ⟨267, true, (10021/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [84, 92, 16, 116, 53, 99, 40], ⟨478, true, (165091/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [84, 26, 115, 63, 125, 11, 114], ⟨236, true, (126357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [83, 28, 112, 0, 124, 56, 54], ⟨16, true, (168179/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [84, 29, 113, 1, 71, 61, 119], ⟨67, true, (27397/200000)⟩⟩]
def state37 : List Endpoint := [⟨67, true, (27397/200000)⟩, ⟨16, true, (168179/1000000)⟩, ⟨236, true, (126357/1000000)⟩, ⟨478, true, (165091/1000000)⟩, ⟨267, true, (10021/100000)⟩, ⟨247, true, (5611/15625)⟩, ⟨347, true, (1247/6250)⟩, ⟨468, true, (163011/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [85, 30, 114, 2, 41, 18, 16], ⟨69, true, (183181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [85, 108, 29, 3, 6, 7, 102], ⟨467, true, (38439/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [86, 109, 30, 4, 51, 110, 12], ⟨568, true, (48203/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 110, 31, 5, 35, 109, 98], ⟨679, true, (100809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [87, 31, 118, 119, 63, 16], ⟨269, true, (28871/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 40, 33, 120, 122, 115, 43], ⟨368, true, (47647/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [67, 4, 10, 121, 40, 106, 101], ⟨169, true, (64261/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [88, 106, 39, 12, 124, 117, 44], ⟨378, true, (50209/500000)⟩⟩]
def state38 : List Endpoint := [⟨378, true, (50209/500000)⟩, ⟨169, true, (64261/500000)⟩, ⟨368, true, (47647/500000)⟩, ⟨269, true, (28871/200000)⟩, ⟨679, true, (100809/1000000)⟩, ⟨568, true, (48203/250000)⟩, ⟨467, true, (38439/250000)⟩, ⟨69, true, (183181/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨378, true, (50209/500000)⟩, ⟨169, true, (64261/500000)⟩, ⟨368, true, (47647/500000)⟩, ⟨269, true, (28871/200000)⟩, ⟨679, true, (100809/1000000)⟩, ⟨568, true, (48203/250000)⟩, ⟨69, true, (183181/1000000)⟩, ⟨67, true, (27397/200000)⟩, ⟨16, true, (168179/1000000)⟩, ⟨236, true, (126357/1000000)⟩, ⟨478, true, (165091/1000000)⟩, ⟨267, true, (10021/100000)⟩, ⟨347, true, (1247/6250)⟩, ⟨468, true, (163011/1000000)⟩, ⟨689, true, (167881/1000000)⟩, ⟨678, true, (75303/500000)⟩, ⟨128, true, (34987/100000)⟩, ⟨245, true, (188919/500000)⟩, ⟨18, true, (372413/1000000)⟩, ⟨49, true, (413431/1000000)⟩, ⟨34, true, (167189/500000)⟩, ⟨257, true, (3813/31250)⟩, ⟨56, true, (161259/1000000)⟩, ⟨578, true, (130001/1000000)⟩, ⟨346, true, (74189/500000)⟩, ⟨369, true, (6727/50000)⟩, ⟨126, true, (9007/62500)⟩, ⟨168, true, (56379/500000)⟩, ⟨129, true, (23177/200000)⟩, ⟨248, true, (27653/200000)⟩, ⟨156, true, (336877/1000000)⟩, ⟨15, true, (349903/1000000)⟩, ⟨13, true, (70531/200000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 23, 25, 27, 30, 31, 32, 33, 34, 36, 37, 42, 44, 51, 64, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 59, 62, 65, 20, 85, 32], ⟨37, true, (186013/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [38, 56, 61, 11, 30, 43], ⟨247, false, (623471/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [39, 57, 62, 12, 79, 18, 30], ⟨127, true, (98657/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [38, 58, 60, 26, 34, 21, 83], ⟨17, true, (1323/8000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [39, 59, 61, 27, 34, 31, 5], ⟨167, true, (18247/125000)⟩⟩, ⟨.polynomial 60, [16, 9], ⟨249, true, (707869/1000000)⟩⟩, ⟨.polynomial 61, [90, 14, 74], ⟨13, true, (354179/1000000)⟩⟩, ⟨.polynomial 62, [89, 86, 20], ⟨48, true, (349011/1000000)⟩⟩]
def state39 : List Endpoint := [⟨48, true, (349011/1000000)⟩, ⟨13, true, (354179/1000000)⟩, ⟨249, true, (707869/1000000)⟩, ⟨167, true, (18247/125000)⟩, ⟨17, true, (1323/8000)⟩, ⟨127, true, (98657/500000)⟩, ⟨247, false, (623471/1000000)⟩, ⟨37, true, (186013/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [89, 4, 67], ⟨15, true, (2811/8000)⟩⟩, ⟨.polynomial 64, [31, 88, 14], ⟨58, true, (447071/1000000)⟩⟩, ⟨.polynomial 65, [17, 89, 25], ⟨78, true, (380591/1000000)⟩⟩, ⟨.polynomial 83, [90, 17, 25], ⟨89, true, (222031/500000)⟩⟩, ⟨.polynomial 84, [21, 38, 80], ⟨123, true, (363469/1000000)⟩⟩, ⟨.polynomial 66, [22, 16, 38], ⟨239, true, (101313/250000)⟩⟩, ⟨.polynomial 67, [35, 11, 73], ⟨125, true, (41233/100000)⟩⟩, ⟨.polynomial 68, [90, 89, 20], ⟨258, true, (94703/250000)⟩⟩]
def state40 : List Endpoint := [⟨258, true, (94703/250000)⟩, ⟨125, true, (41233/100000)⟩, ⟨239, true, (101313/250000)⟩, ⟨123, true, (363469/1000000)⟩, ⟨89, true, (222031/500000)⟩, ⟨78, true, (380591/1000000)⟩, ⟨58, true, (447071/1000000)⟩, ⟨15, true, (2811/8000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 70, [27, 90, 31], ⟨278, true, (42977/125000)⟩⟩, ⟨.polynomial 71, [91, 20, 31], ⟨289, true, (101309/250000)⟩⟩, ⟨.polynomial 1, [30, 85, 78], ⟨349, true, (4819/12500)⟩⟩, ⟨.polynomial 72, [29, 79, 74], ⟨489, true, (351091/1000000)⟩⟩, ⟨.polynomial 73, [79, 54, 15], ⟨156, true, (33847/100000)⟩⟩, ⟨.polynomial 74, [55, 78, 25], ⟨569, true, (293303/1000000)⟩⟩, ⟨.polynomial 2, [110, 50, 109, 16, 65], ⟨29, true, (22399/200000)⟩⟩, ⟨.polynomial 3, [101, 17, 9, 52, 64], ⟨234, true, (27807/200000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (27807/200000)⟩, ⟨29, true, (22399/200000)⟩, ⟨569, true, (293303/1000000)⟩, ⟨156, true, (33847/100000)⟩, ⟨489, true, (351091/1000000)⟩, ⟨349, true, (4819/12500)⟩, ⟨289, true, (101309/250000)⟩, ⟨278, true, (42977/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 6, [11, 95, 102, 96, 71], ⟨138, true, (2873/25000)⟩⟩, ⟨.polynomial 75, [103, 6, 11, 96, 72], ⟨389, true, (27857/250000)⟩⟩, ⟨.polynomial 7, [2, 6, 20, 97, 66], ⟨248, true, (17383/125000)⟩⟩, ⟨.polynomial 12, [99, 6, 95, 93, 66], ⟨146, true, (204181/1000000)⟩⟩, ⟨.polynomial 13, [5, 89, 108, 22, 79], ⟨129, true, (115947/1000000)⟩⟩, ⟨.polynomial 85, [109, 9, 17, 90, 80], ⟨189, true, (46743/250000)⟩⟩, ⟨.polynomial 14, [24, 85, 12, 90, 67], ⟨279, true, (74459/500000)⟩⟩, ⟨.polynomial 17, [104, 27, 97, 30, 103, 112, 70], ⟨47, true, (189691/1000000)⟩⟩]
def state42 : List Endpoint := [⟨47, true, (189691/1000000)⟩, ⟨279, true, (74459/500000)⟩, ⟨189, true, (46743/250000)⟩, ⟨129, true, (115947/1000000)⟩, ⟨146, true, (204181/1000000)⟩, ⟨248, true, (17383/125000)⟩, ⟨389, true, (27857/250000)⟩, ⟨138, true, (2873/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 78, [102, 111, 11, 115, 100, 22, 80], ⟨356, true, (40669/250000)⟩⟩, ⟨.polynomial 79, [101, 17, 35, 18, 8, 108, 79], ⟨168, true, (56581/500000)⟩⟩, ⟨.polynomial 21, [104, 120, 25, 43, 27, 109, 88], ⟨126, true, (144639/1000000)⟩⟩, ⟨.polynomial 26, [52, 103, 110, 107, 111, 105, 80], ⟨456, true, (47963/250000)⟩⟩, ⟨.polynomial 27, [97, 45, 7, 60, 30, 104, 79], ⟨369, true, (134957/1000000)⟩⟩, ⟨.polynomial 28, [10, 0, 17, 46, 31, 39, 78], ⟨346, true, (74493/500000)⟩⟩, ⟨.polynomial 80, [119, 18, 27, 101, 28, 98, 89], ⟨578, true, (130931/1000000)⟩⟩, ⟨.polynomial 86, [28, 97, 94, 30, 27, 98, 75], ⟨79, true, (132357/1000000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (132357/1000000)⟩, ⟨578, true, (130931/1000000)⟩, ⟨346, true, (74493/500000)⟩, ⟨369, true, (134957/1000000)⟩, ⟨456, true, (47963/250000)⟩, ⟨126, true, (144639/1000000)⟩, ⟨168, true, (56581/500000)⟩, ⟨356, true, (40669/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨79, true, (132357/1000000)⟩, ⟨578, true, (130931/1000000)⟩, ⟨346, true, (74493/500000)⟩, ⟨369, true, (134957/1000000)⟩, ⟨456, true, (47963/250000)⟩, ⟨126, true, (144639/1000000)⟩, ⟨168, true, (56581/500000)⟩, ⟨356, true, (40669/250000)⟩, ⟨47, true, (189691/1000000)⟩, ⟨279, true, (74459/500000)⟩, ⟨189, true, (46743/250000)⟩, ⟨129, true, (115947/1000000)⟩, ⟨146, true, (204181/1000000)⟩, ⟨248, true, (17383/125000)⟩, ⟨389, true, (27857/250000)⟩, ⟨138, true, (2873/25000)⟩, ⟨29, true, (22399/200000)⟩, ⟨569, true, (293303/1000000)⟩, ⟨156, true, (33847/100000)⟩, ⟨489, true, (351091/1000000)⟩, ⟨278, true, (42977/125000)⟩, ⟨258, true, (94703/250000)⟩, ⟨89, true, (222031/500000)⟩, ⟨78, true, (380591/1000000)⟩, ⟨15, true, (2811/8000)⟩, ⟨48, true, (349011/1000000)⟩, ⟨13, true, (354179/1000000)⟩, ⟨249, true, (707869/1000000)⟩, ⟨17, true, (1323/8000)⟩, ⟨247, false, (623471/1000000)⟩, ⟨37, true, (186013/500000)⟩, ⟨378, true, (50209/500000)⟩, ⟨69, true, (183181/1000000)⟩, ⟨16, true, (168179/1000000)⟩, ⟨236, true, (126357/1000000)⟩, ⟨478, true, (165091/1000000)⟩, ⟨49, true, (413431/1000000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 28, 29, 31, 32, 33, 34, 36, 38, 39, 40, 46, 48, 49, 50, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 30, [92, 17, 36, 79, 16, 4, 46], ⟨56, true, (161743/1000000)⟩⟩, ⟨.polynomial 31, [93, 62, 28, 86, 17, 70, 56], ⟨257, true, (122057/1000000)⟩⟩, ⟨.polynomial 34, [83, 61, 67, 22, 13, 37, 48], ⟨178, true, (18333/100000)⟩⟩, ⟨.polynomial 37, [91, 89, 5], ⟨34, true, (167493/500000)⟩⟩, ⟨.polynomial 81, [92, 36, 7], ⟨39, true, (205569/500000)⟩⟩, ⟨.polynomial 40, [13, 5, 69], ⟨49, true, (51881/125000)⟩⟩, ⟨.polynomial 43, [91, 6, 67], ⟨59, true, (318357/1000000)⟩⟩, ⟨.polynomial 44, [40, 90, 13], ⟨18, true, (374341/1000000)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (374341/1000000)⟩, ⟨59, true, (318357/1000000)⟩, ⟨49, true, (51881/125000)⟩, ⟨39, true, (205569/500000)⟩, ⟨34, true, (167493/500000)⟩, ⟨178, true, (18333/100000)⟩, ⟨257, true, (122057/1000000)⟩, ⟨56, true, (161743/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 82, [42, 13, 80], ⟨123, true, (90999/250000)⟩⟩, ⟨.polynomial 47, [89, 88, 13], ⟨245, true, (94463/250000)⟩⟩, ⟨.polynomial 50, [8, 19, 71], ⟨259, true, (14559/40000)⟩⟩, ⟨.polynomial 51, [16, 89, 17], ⟨128, true, (350801/1000000)⟩⟩, ⟨.polynomial 54, [75, 13, 9], ⟨158, true, (407261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 85, 46, 101, 36, 44, 10], ⟨678, true, (7579/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [71, 86, 47, 102, 36, 28, 24], ⟨689, true, (10559/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 18, 47, 103, 40, 90, 34], ⟨468, true, (163491/1000000)⟩⟩]
def state45 : List Endpoint := [⟨468, true, (163491/1000000)⟩, ⟨689, true, (10559/62500)⟩, ⟨678, true, (7579/50000)⟩, ⟨158, true, (407261/1000000)⟩, ⟨128, true, (350801/1000000)⟩, ⟨259, true, (14559/40000)⟩, ⟨245, true, (94463/250000)⟩, ⟨123, true, (90999/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 79, 44, 101, 106, 95, 21], ⟨267, true, (25069/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [71, 80, 45, 102, 13, 94, 93], ⟨347, true, (99803/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [71, 79, 18, 103, 110, 8, 45], ⟨247, true, (44907/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [72, 80, 19, 104, 44, 87, 38], ⟨478, true, (82721/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 26, 103, 53, 113, 11, 102], ⟨236, true, (12647/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [71, 28, 100, 0, 112, 47, 45], ⟨16, true, (168653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [72, 29, 101, 1, 59, 52, 107], ⟨67, true, (68643/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [73, 30, 102, 2, 39, 18, 16], ⟨69, true, (183601/1000000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (183601/1000000)⟩, ⟨67, true, (68643/500000)⟩, ⟨16, true, (168653/1000000)⟩, ⟨236, true, (12647/100000)⟩, ⟨478, true, (82721/500000)⟩, ⟨247, true, (44907/125000)⟩, ⟨347, true, (99803/500000)⟩, ⟨267, true, (25069/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [73, 96, 29, 3, 5, 6, 90], ⟨467, true, (153881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [74, 97, 30, 4, 46, 98, 12], ⟨568, true, (96747/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 98, 31, 5, 35, 97, 86], ⟨679, true, (100879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 31, 106, 107, 54, 16], ⟨269, true, (28893/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 40, 33, 108, 110, 103, 43], ⟨368, true, (3813/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [58, 4, 12, 109, 40, 94, 89], ⟨169, true, (64289/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 94, 39, 11, 112, 105, 44], ⟨378, true, (100553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 94, 97, 100, 27, 120, 57], ⟨37, true, (186343/500000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (186343/500000)⟩, ⟨378, true, (100553/1000000)⟩, ⟨169, true, (64289/500000)⟩, ⟨368, true, (3813/40000)⟩, ⟨269, true, (28893/200000)⟩, ⟨679, true, (100879/1000000)⟩, ⟨568, true, (96747/500000)⟩, ⟨467, true, (153881/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨37, true, (186343/500000)⟩, ⟨378, true, (100553/1000000)⟩, ⟨169, true, (64289/500000)⟩, ⟨368, true, (3813/40000)⟩, ⟨269, true, (28893/200000)⟩, ⟨679, true, (100879/1000000)⟩, ⟨568, true, (96747/500000)⟩, ⟨69, true, (183601/1000000)⟩, ⟨67, true, (68643/500000)⟩, ⟨16, true, (168653/1000000)⟩, ⟨236, true, (12647/100000)⟩, ⟨478, true, (82721/500000)⟩, ⟨347, true, (99803/500000)⟩, ⟨267, true, (25069/250000)⟩, ⟨468, true, (163491/1000000)⟩, ⟨689, true, (10559/62500)⟩, ⟨678, true, (7579/50000)⟩, ⟨128, true, (350801/1000000)⟩, ⟨245, true, (94463/250000)⟩, ⟨18, true, (374341/1000000)⟩, ⟨49, true, (51881/125000)⟩, ⟨257, true, (122057/1000000)⟩, ⟨56, true, (161743/1000000)⟩, ⟨578, true, (130931/1000000)⟩, ⟨346, true, (74493/500000)⟩, ⟨369, true, (134957/1000000)⟩, ⟨126, true, (144639/1000000)⟩, ⟨168, true, (56581/500000)⟩, ⟨129, true, (115947/1000000)⟩, ⟨248, true, (17383/125000)⟩, ⟨156, true, (33847/100000)⟩, ⟨15, true, (2811/8000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 24, 26, 30, 31, 33, 34, 35, 37, 38, 43, 45, 50, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [36, 54, 59, 11, 29, 41], ⟨247, false, (155841/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [37, 55, 60, 12, 77, 18, 29], ⟨127, true, (49371/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [36, 56, 58, 25, 33, 21, 81], ⟨17, true, (82917/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [37, 57, 59, 26, 33, 30, 5], ⟨167, true, (2289/15625)⟩⟩, ⟨.polynomial 60, [17, 9], ⟨249, true, (141601/200000)⟩⟩, ⟨.polynomial 61, [88, 14, 72], ⟨13, true, (354653/1000000)⟩⟩, ⟨.polynomial 62, [87, 84, 20], ⟨48, true, (349491/1000000)⟩⟩, ⟨.polynomial 63, [87, 4, 65], ⟨15, true, (175917/500000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (175917/500000)⟩, ⟨48, true, (349491/1000000)⟩, ⟨13, true, (354653/1000000)⟩, ⟨249, true, (141601/200000)⟩, ⟨167, true, (2289/15625)⟩, ⟨17, true, (82917/500000)⟩, ⟨127, true, (49371/250000)⟩, ⟨247, false, (155841/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [30, 86, 14], ⟨58, true, (448237/1000000)⟩⟩, ⟨.polynomial 65, [17, 87, 25], ⟨78, true, (190933/500000)⟩⟩, ⟨.polynomial 83, [88, 17, 25], ⟨89, true, (89109/200000)⟩⟩, ⟨.polynomial 84, [21, 37, 78], ⟨123, true, (364109/1000000)⟩⟩, ⟨.polynomial 66, [22, 16, 37], ⟨239, true, (101473/250000)⟩⟩, ⟨.polynomial 67, [34, 11, 71], ⟨125, true, (412541/1000000)⟩⟩, ⟨.polynomial 68, [88, 87, 20], ⟨258, true, (189747/500000)⟩⟩, ⟨.polynomial 70, [28, 88, 31], ⟨278, true, (43107/125000)⟩⟩]
def state49 : List Endpoint := [⟨278, true, (43107/125000)⟩, ⟨258, true, (189747/500000)⟩, ⟨125, true, (412541/1000000)⟩, ⟨239, true, (101473/250000)⟩, ⟨123, true, (364109/1000000)⟩, ⟨89, true, (89109/200000)⟩, ⟨78, true, (190933/500000)⟩, ⟨58, true, (448237/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 71, [89, 20, 31], ⟨289, true, (406409/1000000)⟩⟩, ⟨.polynomial 1, [29, 83, 76], ⟨349, true, (192803/500000)⟩⟩, ⟨.polynomial 72, [29, 77, 72], ⟨489, true, (175721/500000)⟩⟩, ⟨.polynomial 73, [77, 52, 15], ⟨156, true, (33899/100000)⟩⟩, ⟨.polynomial 74, [53, 76, 25], ⟨569, true, (293373/1000000)⟩⟩, ⟨.polynomial 2, [108, 49, 107, 16, 63], ⟨29, true, (11203/100000)⟩⟩, ⟨.polynomial 3, [99, 17, 9, 51, 62], ⟨234, true, (139521/1000000)⟩⟩, ⟨.polynomial 6, [11, 93, 100, 94, 69], ⟨138, true, (11501/100000)⟩⟩]
def state50 : List Endpoint := [⟨138, true, (11501/100000)⟩, ⟨234, true, (139521/1000000)⟩, ⟨29, true, (11203/100000)⟩, ⟨569, true, (293373/1000000)⟩, ⟨156, true, (33899/100000)⟩, ⟨489, true, (175721/500000)⟩, ⟨349, true, (192803/500000)⟩, ⟨289, true, (406409/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 75, [101, 6, 11, 94, 70], ⟨389, true, (111531/1000000)⟩⟩, ⟨.polynomial 7, [2, 6, 20, 95, 64], ⟨248, true, (27869/200000)⟩⟩, ⟨.polynomial 12, [97, 6, 93, 91, 64], ⟨146, true, (204449/1000000)⟩⟩, ⟨.polynomial 13, [5, 87, 106, 22, 77], ⟨129, true, (57987/500000)⟩⟩, ⟨.polynomial 85, [107, 9, 17, 88, 78], ⟨189, true, (37501/200000)⟩⟩, ⟨.polynomial 14, [24, 83, 12, 88, 65], ⟨279, true, (149093/1000000)⟩⟩, ⟨.polynomial 17, [102, 27, 95, 30, 101, 110, 68], ⟨47, true, (94983/500000)⟩⟩, ⟨.polynomial 78, [100, 109, 11, 113, 98, 22, 78], ⟨356, true, (40721/250000)⟩⟩]
def state51 : List Endpoint := [⟨356, true, (40721/250000)⟩, ⟨47, true, (94983/500000)⟩, ⟨279, true, (149093/1000000)⟩, ⟨189, true, (37501/200000)⟩, ⟨129, true, (57987/500000)⟩, ⟨146, true, (204449/1000000)⟩, ⟨248, true, (27869/200000)⟩, ⟨389, true, (111531/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 79, [99, 17, 35, 18, 8, 106, 77], ⟨168, true, (113301/1000000)⟩⟩, ⟨.polynomial 21, [102, 118, 25, 43, 27, 107, 86], ⟨126, true, (181/1250)⟩⟩, ⟨.polynomial 26, [52, 101, 108, 105, 109, 103, 78], ⟨456, true, (95927/500000)⟩⟩, ⟨.polynomial 27, [95, 45, 7, 59, 30, 102, 77], ⟨369, true, (33773/250000)⟩⟩, ⟨.polynomial 28, [10, 0, 17, 46, 31, 39, 76], ⟨346, true, (149187/1000000)⟩⟩, ⟨.polynomial 80, [117, 18, 27, 99, 28, 96, 87], ⟨578, true, (131241/1000000)⟩⟩, ⟨.polynomial 86, [28, 95, 92, 30, 27, 96, 73], ⟨79, true, (132719/1000000)⟩⟩, ⟨.polynomial 30, [126, 18, 59, 113, 17, 4, 80], ⟨56, true, (32389/200000)⟩⟩]
def state52 : List Endpoint := [⟨56, true, (32389/200000)⟩, ⟨79, true, (132719/1000000)⟩, ⟨578, true, (131241/1000000)⟩, ⟨346, true, (149187/1000000)⟩, ⟨369, true, (33773/250000)⟩, ⟨456, true, (95927/500000)⟩, ⟨126, true, (181/1250)⟩, ⟨168, true, (113301/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨56, true, (32389/200000)⟩, ⟨79, true, (132719/1000000)⟩, ⟨578, true, (131241/1000000)⟩, ⟨346, true, (149187/1000000)⟩, ⟨369, true, (33773/250000)⟩, ⟨456, true, (95927/500000)⟩, ⟨126, true, (181/1250)⟩, ⟨168, true, (113301/1000000)⟩, ⟨356, true, (40721/250000)⟩, ⟨47, true, (94983/500000)⟩, ⟨279, true, (149093/1000000)⟩, ⟨189, true, (37501/200000)⟩, ⟨129, true, (57987/500000)⟩, ⟨146, true, (204449/1000000)⟩, ⟨248, true, (27869/200000)⟩, ⟨389, true, (111531/1000000)⟩, ⟨138, true, (11501/100000)⟩, ⟨29, true, (11203/100000)⟩, ⟨156, true, (33899/100000)⟩, ⟨489, true, (175721/500000)⟩, ⟨278, true, (43107/125000)⟩, ⟨258, true, (189747/500000)⟩, ⟨89, true, (89109/200000)⟩, ⟨78, true, (190933/500000)⟩, ⟨15, true, (175917/500000)⟩, ⟨48, true, (349491/1000000)⟩, ⟨13, true, (354653/1000000)⟩, ⟨249, true, (141601/200000)⟩, ⟨17, true, (82917/500000)⟩, ⟨247, false, (155841/250000)⟩, ⟨37, true, (186343/500000)⟩, ⟨378, true, (100553/1000000)⟩, ⟨69, true, (183601/1000000)⟩, ⟨16, true, (168653/1000000)⟩, ⟨236, true, (12647/100000)⟩, ⟨478, true, (82721/500000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 24, 25, 29, 30, 32, 33, 34, 35, 37, 39, 40, 41, 47, 49, 50, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 31, [91, 60, 27, 84, 17, 68, 54], ⟨257, true, (30519/250000)⟩⟩, ⟨.polynomial 34, [81, 59, 65, 21, 13, 36, 46], ⟨178, true, (183713/1000000)⟩⟩, ⟨.polynomial 37, [89, 87, 5], ⟨34, true, (335187/1000000)⟩⟩, ⟨.polynomial 81, [90, 35, 7], ⟨39, true, (411693/1000000)⟩⟩, ⟨.polynomial 40, [13, 5, 67], ⟨49, true, (83137/200000)⟩⟩, ⟨.polynomial 43, [89, 6, 65], ⟨59, true, (318719/1000000)⟩⟩, ⟨.polynomial 44, [39, 88, 13], ⟨18, true, (187477/500000)⟩⟩, ⟨.polynomial 82, [41, 13, 78], ⟨123, true, (36427/100000)⟩⟩]
def state53 : List Endpoint := [⟨123, true, (36427/100000)⟩, ⟨18, true, (187477/500000)⟩, ⟨59, true, (318719/1000000)⟩, ⟨49, true, (83137/200000)⟩, ⟨39, true, (411693/1000000)⟩, ⟨34, true, (335187/1000000)⟩, ⟨178, true, (183713/1000000)⟩, ⟨257, true, (30519/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 47, [87, 86, 13], ⟨245, true, (188927/500000)⟩⟩, ⟨.polynomial 50, [8, 19, 69], ⟨259, true, (364169/1000000)⟩⟩, ⟨.polynomial 51, [16, 87, 17], ⟨128, true, (351101/1000000)⟩⟩, ⟨.polynomial 54, [73, 13, 9], ⟨158, true, (203977/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 83, 45, 99, 35, 43, 10], ⟨678, true, (151911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 84, 46, 100, 35, 28, 24], ⟨689, true, (84651/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 18, 46, 101, 39, 88, 33], ⟨468, true, (3273/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 77, 43, 99, 104, 93, 21], ⟨267, true, (100299/1000000)⟩⟩]
def state54 : List Endpoint := [⟨267, true, (100299/1000000)⟩, ⟨468, true, (3273/20000)⟩, ⟨689, true, (84651/500000)⟩, ⟨678, true, (151911/1000000)⟩, ⟨158, true, (203977/500000)⟩, ⟨128, true, (351101/1000000)⟩, ⟨259, true, (364169/1000000)⟩, ⟨245, true, (188927/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 78, 44, 100, 13, 92, 91], ⟨347, true, (99817/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 77, 18, 101, 108, 8, 44], ⟨247, true, (35933/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [70, 78, 19, 102, 43, 85, 37], ⟨478, true, (165559/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [70, 26, 101, 52, 111, 11, 100], ⟨236, true, (126503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 28, 98, 0, 110, 46, 44], ⟨16, true, (211/1250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [70, 29, 99, 1, 57, 51, 105], ⟨67, true, (6869/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [71, 30, 100, 2, 39, 18, 16], ⟨69, true, (45941/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [71, 94, 29, 3, 5, 6, 88], ⟨467, true, (38481/250000)⟩⟩]
def state55 : List Endpoint := [⟨467, true, (38481/250000)⟩, ⟨69, true, (45941/250000)⟩, ⟨67, true, (6869/50000)⟩, ⟨16, true, (211/1250)⟩, ⟨236, true, (126503/1000000)⟩, ⟨478, true, (165559/1000000)⟩, ⟨247, true, (35933/100000)⟩, ⟨347, true, (99817/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [72, 95, 30, 4, 45, 96, 12], ⟨568, true, (96869/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 96, 31, 5, 35, 95, 84], ⟨679, true, (12613/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [73, 31, 104, 105, 53, 16], ⟨269, true, (14451/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 40, 33, 106, 108, 101, 43], ⟨368, true, (19067/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [57, 4, 12, 107, 40, 92, 87], ⟨169, true, (643/5000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 92, 39, 11, 110, 103, 44], ⟨378, true, (100597/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 92, 95, 98, 27, 118, 56], ⟨37, true, (372899/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [71, 89, 94, 12, 45, 76], ⟨247, false, (311663/500000)⟩⟩]
def state56 : List Endpoint := [⟨247, false, (311663/500000)⟩, ⟨37, true, (372899/1000000)⟩, ⟨378, true, (100597/1000000)⟩, ⟨169, true, (643/5000)⟩, ⟨368, true, (19067/200000)⟩, ⟨269, true, (14451/100000)⟩, ⟨679, true, (12613/125000)⟩, ⟨568, true, (96869/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨247, false, (311663/500000)⟩, ⟨37, true, (372899/1000000)⟩, ⟨378, true, (100597/1000000)⟩, ⟨169, true, (643/5000)⟩, ⟨368, true, (19067/200000)⟩, ⟨269, true, (14451/100000)⟩, ⟨679, true, (12613/125000)⟩, ⟨568, true, (96869/500000)⟩, ⟨69, true, (45941/250000)⟩, ⟨67, true, (6869/50000)⟩, ⟨16, true, (211/1250)⟩, ⟨236, true, (126503/1000000)⟩, ⟨478, true, (165559/1000000)⟩, ⟨347, true, (99817/500000)⟩, ⟨267, true, (100299/1000000)⟩, ⟨468, true, (3273/20000)⟩, ⟨689, true, (84651/500000)⟩, ⟨678, true, (151911/1000000)⟩, ⟨128, true, (351101/1000000)⟩, ⟨245, true, (188927/500000)⟩, ⟨18, true, (187477/500000)⟩, ⟨49, true, (83137/200000)⟩, ⟨257, true, (30519/250000)⟩, ⟨56, true, (32389/200000)⟩, ⟨578, true, (131241/1000000)⟩, ⟨346, true, (149187/1000000)⟩, ⟨369, true, (33773/250000)⟩, ⟨456, true, (95927/500000)⟩, ⟨126, true, (181/1250)⟩, ⟨168, true, (113301/1000000)⟩, ⟨129, true, (57987/500000)⟩, ⟨248, true, (27869/200000)⟩, ⟨156, true, (33899/100000)⟩, ⟨15, true, (175917/500000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 25, 27, 31, 32, 34, 35, 36, 37, 38, 39, 44, 46, 50, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [38, 56, 61, 12, 78, 18, 30], ⟨127, true, (24693/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [37, 57, 59, 25, 34, 21, 82], ⟨17, true, (165979/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [38, 58, 60, 26, 34, 31, 5], ⟨167, true, (146671/1000000)⟩⟩, ⟨.polynomial 60, [17, 9], ⟨249, true, (708053/1000000)⟩⟩, ⟨.polynomial 61, [89, 14, 73], ⟨13, true, (887/2500)⟩⟩, ⟨.polynomial 62, [88, 85, 20], ⟨48, true, (6993/20000)⟩⟩, ⟨.polynomial 63, [88, 4, 66], ⟨15, true, (351979/1000000)⟩⟩, ⟨.polynomial 64, [30, 87, 14], ⟨58, true, (448683/1000000)⟩⟩]
def state57 : List Endpoint := [⟨58, true, (448683/1000000)⟩, ⟨15, true, (351979/1000000)⟩, ⟨48, true, (6993/20000)⟩, ⟨13, true, (887/2500)⟩, ⟨249, true, (708053/1000000)⟩, ⟨167, true, (146671/1000000)⟩, ⟨17, true, (165979/1000000)⟩, ⟨127, true, (24693/125000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [17, 88, 25], ⟨78, true, (382291/1000000)⟩⟩, ⟨.polynomial 83, [89, 17, 25], ⟨89, true, (223033/500000)⟩⟩, ⟨.polynomial 84, [21, 38, 79], ⟨123, true, (364303/1000000)⟩⟩, ⟨.polynomial 66, [22, 16, 37], ⟨239, true, (81221/200000)⟩⟩, ⟨.polynomial 67, [34, 11, 72], ⟨125, true, (20631/50000)⟩⟩, ⟨.polynomial 68, [89, 88, 20], ⟨258, true, (189869/500000)⟩⟩, ⟨.polynomial 70, [28, 89, 31], ⟨278, true, (34521/100000)⟩⟩, ⟨.polynomial 71, [90, 20, 31], ⟨289, true, (101703/250000)⟩⟩]
def state58 : List Endpoint := [⟨289, true, (101703/250000)⟩, ⟨278, true, (34521/100000)⟩, ⟨258, true, (189869/500000)⟩, ⟨125, true, (20631/50000)⟩, ⟨239, true, (81221/200000)⟩, ⟨123, true, (364303/1000000)⟩, ⟨89, true, (223033/500000)⟩, ⟨78, true, (382291/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 1, [29, 84, 77], ⟨349, true, (192817/500000)⟩⟩, ⟨.polynomial 72, [29, 78, 73], ⟨489, true, (351559/1000000)⟩⟩, ⟨.polynomial 73, [78, 53, 15], ⟨156, true, (67833/200000)⟩⟩, ⟨.polynomial 74, [54, 77, 25], ⟨569, true, (146699/500000)⟩⟩, ⟨.polynomial 2, [109, 50, 108, 16, 64], ⟨29, true, (112043/1000000)⟩⟩, ⟨.polynomial 3, [100, 17, 9, 52, 63], ⟨234, true, (13969/100000)⟩⟩, ⟨.polynomial 6, [11, 94, 101, 95, 70], ⟨138, true, (57519/500000)⟩⟩, ⟨.polynomial 75, [102, 6, 11, 95, 71], ⟨389, true, (27891/250000)⟩⟩]
def state59 : List Endpoint := [⟨389, true, (27891/250000)⟩, ⟨138, true, (57519/500000)⟩, ⟨234, true, (13969/100000)⟩, ⟨29, true, (112043/1000000)⟩, ⟨569, true, (146699/500000)⟩, ⟨156, true, (67833/200000)⟩, ⟨489, true, (351559/1000000)⟩, ⟨349, true, (192817/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 7, [2, 6, 20, 96, 65], ⟨248, true, (139443/1000000)⟩⟩, ⟨.polynomial 12, [98, 6, 94, 92, 65], ⟨146, true, (204539/1000000)⟩⟩, ⟨.polynomial 13, [5, 88, 107, 22, 78], ⟨129, true, (115983/1000000)⟩⟩, ⟨.polynomial 85, [108, 9, 17, 89, 79], ⟨189, true, (187691/1000000)⟩⟩, ⟨.polynomial 14, [24, 84, 12, 89, 66], ⟨279, true, (149153/1000000)⟩⟩, ⟨.polynomial 17, [103, 27, 96, 30, 102, 111, 69], ⟨47, true, (95027/500000)⟩⟩, ⟨.polynomial 78, [101, 110, 11, 114, 99, 22, 79], ⟨356, true, (162961/1000000)⟩⟩, ⟨.polynomial 79, [100, 17, 35, 18, 8, 107, 78], ⟨168, true, (2267/20000)⟩⟩]
def state60 : List Endpoint := [⟨168, true, (2267/20000)⟩, ⟨356, true, (162961/1000000)⟩, ⟨47, true, (95027/500000)⟩, ⟨279, true, (149153/1000000)⟩, ⟨189, true, (187691/1000000)⟩, ⟨129, true, (115983/1000000)⟩, ⟨146, true, (204539/1000000)⟩, ⟨248, true, (139443/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 21, [103, 119, 25, 43, 27, 108, 87], ⟨126, true, (2897/20000)⟩⟩, ⟨.polynomial 27, [95, 44, 6, 58, 29, 102, 77], ⟨369, true, (4223/31250)⟩⟩, ⟨.polynomial 28, [9, 0, 16, 45, 30, 38, 76], ⟨346, true, (37313/250000)⟩⟩, ⟨.polynomial 80, [117, 17, 26, 99, 27, 96, 87], ⟨578, true, (131351/1000000)⟩⟩, ⟨.polynomial 86, [27, 95, 92, 29, 26, 96, 73], ⟨79, true, (132841/1000000)⟩⟩, ⟨.polynomial 30, [126, 17, 58, 113, 16, 64, 80], ⟨56, true, (162023/1000000)⟩⟩, ⟨.polynomial 31, [127, 96, 34, 120, 17, 104, 90], ⟨257, true, (122083/1000000)⟩⟩, ⟨.polynomial 34, [117, 95, 101, 24, 12, 51, 82], ⟨178, true, (183843/1000000)⟩⟩]
def state61 : List Endpoint := [⟨178, true, (183843/1000000)⟩, ⟨257, true, (122083/1000000)⟩, ⟨56, true, (162023/1000000)⟩, ⟨79, true, (132841/1000000)⟩, ⟨578, true, (131351/1000000)⟩, ⟨346, true, (37313/250000)⟩, ⟨369, true, (4223/31250)⟩, ⟨126, true, (2897/20000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨178, true, (183843/1000000)⟩, ⟨257, true, (122083/1000000)⟩, ⟨56, true, (162023/1000000)⟩, ⟨79, true, (132841/1000000)⟩, ⟨578, true, (131351/1000000)⟩, ⟨346, true, (37313/250000)⟩, ⟨369, true, (4223/31250)⟩, ⟨126, true, (2897/20000)⟩, ⟨168, true, (2267/20000)⟩, ⟨356, true, (162961/1000000)⟩, ⟨47, true, (95027/500000)⟩, ⟨279, true, (149153/1000000)⟩, ⟨189, true, (187691/1000000)⟩, ⟨129, true, (115983/1000000)⟩, ⟨146, true, (204539/1000000)⟩, ⟨248, true, (139443/1000000)⟩, ⟨389, true, (27891/250000)⟩, ⟨138, true, (57519/500000)⟩, ⟨29, true, (112043/1000000)⟩, ⟨156, true, (67833/200000)⟩, ⟨489, true, (351559/1000000)⟩, ⟨258, true, (189869/500000)⟩, ⟨89, true, (223033/500000)⟩, ⟨78, true, (382291/1000000)⟩, ⟨15, true, (351979/1000000)⟩, ⟨48, true, (6993/20000)⟩, ⟨13, true, (887/2500)⟩, ⟨249, true, (708053/1000000)⟩, ⟨17, true, (165979/1000000)⟩, ⟨247, false, (311663/500000)⟩, ⟨37, true, (372899/1000000)⟩, ⟨378, true, (100597/1000000)⟩, ⟨69, true, (45941/250000)⟩, ⟨16, true, (211/1250)⟩, ⟨236, true, (126503/1000000)⟩, ⟨245, true, (188927/500000)⟩, ⟨456, true, (95927/500000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 26, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 48, 50, 51, 59, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 37, [88, 86, 5], ⟨34, true, (83813/250000)⟩⟩, ⟨.polynomial 81, [89, 33, 7], ⟨39, true, (4119/10000)⟩⟩, ⟨.polynomial 40, [12, 5, 66], ⟨49, true, (83179/200000)⟩⟩, ⟨.polynomial 43, [88, 6, 64], ⟨59, true, (318841/1000000)⟩⟩, ⟨.polynomial 44, [37, 87, 12], ⟨18, true, (7503/20000)⟩⟩, ⟨.polynomial 82, [39, 12, 77], ⟨123, true, (364353/1000000)⟩⟩, ⟨.polynomial 50, [7, 17, 67], ⟨259, true, (91059/250000)⟩⟩, ⟨.polynomial 51, [14, 85, 15], ⟨128, true, (439/1250)⟩⟩]
def state62 : List Endpoint := [⟨128, true, (439/1250)⟩, ⟨259, true, (91059/250000)⟩, ⟨123, true, (364353/1000000)⟩, ⟨18, true, (7503/20000)⟩, ⟨59, true, (318841/1000000)⟩, ⟨49, true, (83179/200000)⟩, ⟨39, true, (4119/10000)⟩, ⟨34, true, (83813/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 54, [71, 12, 8], ⟨158, true, (204097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 81, 42, 97, 32, 40, 9], ⟨678, true, (152021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 82, 43, 98, 32, 26, 22], ⟨689, true, (84713/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [67, 17, 43, 99, 36, 86, 31], ⟨468, true, (163703/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 75, 40, 97, 102, 91, 19], ⟨267, true, (50153/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 76, 41, 98, 12, 90, 89], ⟨347, true, (199643/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 75, 17, 99, 106, 49, 41], ⟨247, true, (71871/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [68, 76, 18, 100, 40, 83, 35], ⟨478, true, (82799/500000)⟩⟩]
def state63 : List Endpoint := [⟨478, true, (82799/500000)⟩, ⟨247, true, (71871/200000)⟩, ⟨347, true, (199643/1000000)⟩, ⟨267, true, (50153/500000)⟩, ⟨468, true, (163703/1000000)⟩, ⟨689, true, (84713/500000)⟩, ⟨678, true, (152021/1000000)⟩, ⟨158, true, (204097/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 24, 99, 49, 109, 10, 98], ⟨236, true, (63257/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [67, 26, 96, 0, 108, 43, 41], ⟨16, true, (84423/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [68, 27, 97, 1, 55, 48, 103], ⟨67, true, (137411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [69, 28, 98, 2, 37, 17, 15], ⟨69, true, (183823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [69, 92, 27, 3, 5, 6, 86], ⟨467, true, (153937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [70, 93, 28, 4, 42, 94, 12], ⟨568, true, (6057/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 94, 29, 5, 33, 93, 82], ⟨679, true, (6307/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 59, 102, 103, 50, 16], ⟨269, true, (5781/40000)⟩⟩]
def state64 : List Endpoint := [⟨269, true, (5781/40000)⟩, ⟨679, true, (6307/62500)⟩, ⟨568, true, (6057/31250)⟩, ⟨467, true, (153937/1000000)⟩, ⟨69, true, (183823/1000000)⟩, ⟨67, true, (137411/1000000)⟩, ⟨16, true, (84423/500000)⟩, ⟨236, true, (63257/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 38, 31, 104, 106, 99, 41], ⟨368, true, (47669/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [54, 4, 12, 105, 38, 90, 85], ⟨169, true, (128607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 90, 37, 11, 108, 101, 42], ⟨378, true, (100611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [69, 90, 93, 96, 26, 116, 53], ⟨37, true, (372967/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [69, 87, 92, 12, 43, 74], ⟨247, false, (623313/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [70, 88, 93, 13, 110, 21, 42], ⟨127, true, (49391/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [69, 89, 91, 34, 54, 25, 114], ⟨17, true, (6641/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [70, 90, 92, 35, 50, 39, 5], ⟨167, true, (146731/1000000)⟩⟩]
def state65 : List Endpoint := [⟨167, true, (146731/1000000)⟩, ⟨17, true, (6641/40000)⟩, ⟨127, true, (49391/250000)⟩, ⟨247, false, (623313/1000000)⟩, ⟨37, true, (372967/1000000)⟩, ⟨378, true, (100611/1000000)⟩, ⟨169, true, (128607/1000000)⟩, ⟨368, true, (47669/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨167, true, (146731/1000000)⟩, ⟨17, true, (6641/40000)⟩, ⟨127, true, (49391/250000)⟩, ⟨247, false, (623313/1000000)⟩, ⟨37, true, (372967/1000000)⟩, ⟨378, true, (100611/1000000)⟩, ⟨368, true, (47669/500000)⟩, ⟨269, true, (5781/40000)⟩, ⟨679, true, (6307/62500)⟩, ⟨568, true, (6057/31250)⟩, ⟨69, true, (183823/1000000)⟩, ⟨67, true, (137411/1000000)⟩, ⟨16, true, (84423/500000)⟩, ⟨236, true, (63257/500000)⟩, ⟨478, true, (82799/500000)⟩, ⟨347, true, (199643/1000000)⟩, ⟨267, true, (50153/500000)⟩, ⟨468, true, (163703/1000000)⟩, ⟨689, true, (84713/500000)⟩, ⟨678, true, (152021/1000000)⟩, ⟨49, true, (83179/200000)⟩, ⟨257, true, (122083/1000000)⟩, ⟨56, true, (162023/1000000)⟩, ⟨346, true, (37313/250000)⟩, ⟨369, true, (4223/31250)⟩, ⟨126, true, (2897/20000)⟩, ⟨129, true, (115983/1000000)⟩, ⟨248, true, (139443/1000000)⟩, ⟨245, true, (188927/500000)⟩, ⟨456, true, (95927/500000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 29, 33, 34, 37, 38, 39, 45, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 60, [16, 8], ⟨249, true, (177017/250000)⟩⟩, ⟨.polynomial 61, [82, 13, 66], ⟨13, true, (177423/500000)⟩⟩, ⟨.polynomial 62, [81, 78, 19], ⟨48, true, (349703/1000000)⟩⟩, ⟨.polynomial 63, [81, 4, 59], ⟨15, true, (14081/40000)⟩⟩, ⟨.polynomial 64, [26, 80, 13], ⟨58, true, (448847/1000000)⟩⟩, ⟨.polynomial 65, [16, 81, 24], ⟨78, true, (11951/31250)⟩⟩, ⟨.polynomial 83, [82, 16, 24], ⟨89, true, (446249/1000000)⟩⟩, ⟨.polynomial 84, [20, 32, 72], ⟨123, true, (91091/250000)⟩⟩]
def state66 : List Endpoint := [⟨123, true, (91091/250000)⟩, ⟨89, true, (446249/1000000)⟩, ⟨78, true, (11951/31250)⟩, ⟨58, true, (448847/1000000)⟩, ⟨15, true, (14081/40000)⟩, ⟨48, true, (349703/1000000)⟩, ⟨13, true, (177423/500000)⟩, ⟨249, true, (177017/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 66, [21, 15, 32], ⟨239, true, (16247/40000)⟩⟩, ⟨.polynomial 67, [30, 11, 65], ⟨125, true, (412647/1000000)⟩⟩, ⟨.polynomial 68, [82, 81, 19], ⟨258, true, (23739/62500)⟩⟩, ⟨.polynomial 70, [27, 82, 30], ⟨278, true, (345327/1000000)⟩⟩, ⟨.polynomial 71, [83, 19, 30], ⟨289, true, (406951/1000000)⟩⟩, ⟨.polynomial 1, [28, 77, 70], ⟨349, true, (385643/1000000)⟩⟩, ⟨.polynomial 72, [28, 71, 66], ⟨489, true, (175799/500000)⟩⟩, ⟨.polynomial 73, [71, 46, 15], ⟨156, true, (13569/40000)⟩⟩]
def state67 : List Endpoint := [⟨156, true, (13569/40000)⟩, ⟨489, true, (175799/500000)⟩, ⟨349, true, (385643/1000000)⟩, ⟨289, true, (406951/1000000)⟩, ⟨278, true, (345327/1000000)⟩, ⟨258, true, (23739/62500)⟩, ⟨125, true, (412647/1000000)⟩, ⟨239, true, (16247/40000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 74, [47, 70, 24], ⟨569, true, (146703/500000)⟩⟩, ⟨.polynomial 2, [102, 43, 101, 16, 57], ⟨29, true, (7003/62500)⟩⟩, ⟨.polynomial 3, [93, 17, 9, 45, 56], ⟨234, true, (34937/250000)⟩⟩, ⟨.polynomial 6, [11, 87, 94, 88, 63], ⟨138, true, (57523/500000)⟩⟩, ⟨.polynomial 75, [95, 6, 11, 88, 64], ⟨389, true, (13947/125000)⟩⟩, ⟨.polynomial 7, [2, 6, 20, 89, 58], ⟨248, true, (34869/250000)⟩⟩, ⟨.polynomial 12, [91, 6, 87, 85, 58], ⟨146, true, (20457/100000)⟩⟩, ⟨.polynomial 13, [5, 81, 100, 22, 71], ⟨129, true, (115987/1000000)⟩⟩]
def state68 : List Endpoint := [⟨129, true, (115987/1000000)⟩, ⟨146, true, (20457/100000)⟩, ⟨248, true, (34869/250000)⟩, ⟨389, true, (13947/125000)⟩, ⟨138, true, (57523/500000)⟩, ⟨234, true, (34937/250000)⟩, ⟨29, true, (7003/62500)⟩, ⟨569, true, (146703/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 85, [101, 9, 17, 82, 72], ⟨189, true, (187757/1000000)⟩⟩, ⟨.polynomial 14, [24, 77, 12, 82, 59], ⟨279, true, (74587/500000)⟩⟩, ⟨.polynomial 78, [93, 102, 10, 106, 91, 21, 71], ⟨356, true, (40747/250000)⟩⟩, ⟨.polynomial 79, [92, 16, 33, 17, 7, 99, 70], ⟨168, true, (56683/500000)⟩⟩, ⟨.polynomial 21, [95, 111, 24, 41, 26, 100, 79], ⟨126, true, (72433/500000)⟩⟩, ⟨.polynomial 27, [87, 42, 5, 52, 28, 94, 69], ⟨369, true, (2703/20000)⟩⟩, ⟨.polynomial 28, [8, 0, 15, 43, 29, 36, 68], ⟨346, true, (74637/500000)⟩⟩, ⟨.polynomial 80, [109, 16, 25, 91, 26, 88, 79], ⟨578, true, (131389/1000000)⟩⟩]
def state69 : List Endpoint := [⟨578, true, (131389/1000000)⟩, ⟨346, true, (74637/500000)⟩, ⟨369, true, (2703/20000)⟩, ⟨126, true, (72433/500000)⟩, ⟨168, true, (56683/500000)⟩, ⟨356, true, (40747/250000)⟩, ⟨279, true, (74587/500000)⟩, ⟨189, true, (187757/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 86, [26, 87, 84, 28, 25, 88, 65], ⟨79, true, (132883/1000000)⟩⟩, ⟨.polynomial 30, [118, 16, 53, 105, 15, 62, 72], ⟨56, true, (162049/1000000)⟩⟩, ⟨.polynomial 31, [119, 88, 33, 112, 16, 96, 82], ⟨257, true, (24417/200000)⟩⟩, ⟨.polynomial 34, [109, 87, 93, 23, 11, 49, 74], ⟨178, true, (91943/500000)⟩⟩, ⟨.polynomial 37, [117, 115, 5], ⟨34, true, (167637/500000)⟩⟩, ⟨.polynomial 81, [118, 47, 7], ⟨39, true, (411973/1000000)⟩⟩, ⟨.polynomial 43, [116, 5, 92], ⟨59, true, (318883/1000000)⟩⟩, ⟨.polynomial 44, [51, 115, 11], ⟨18, true, (93803/250000)⟩⟩]
def state70 : List Endpoint := [⟨18, true, (93803/250000)⟩, ⟨59, true, (318883/1000000)⟩, ⟨39, true, (411973/1000000)⟩, ⟨34, true, (167637/500000)⟩, ⟨178, true, (91943/500000)⟩, ⟨257, true, (24417/200000)⟩, ⟨56, true, (162049/1000000)⟩, ⟨79, true, (132883/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨18, true, (93803/250000)⟩, ⟨59, true, (318883/1000000)⟩, ⟨39, true, (411973/1000000)⟩, ⟨34, true, (167637/500000)⟩, ⟨178, true, (91943/500000)⟩, ⟨257, true, (24417/200000)⟩, ⟨56, true, (162049/1000000)⟩, ⟨79, true, (132883/1000000)⟩, ⟨578, true, (131389/1000000)⟩, ⟨346, true, (74637/500000)⟩, ⟨369, true, (2703/20000)⟩, ⟨126, true, (72433/500000)⟩, ⟨168, true, (56683/500000)⟩, ⟨356, true, (40747/250000)⟩, ⟨279, true, (74587/500000)⟩, ⟨189, true, (187757/1000000)⟩, ⟨129, true, (115987/1000000)⟩, ⟨146, true, (20457/100000)⟩, ⟨389, true, (13947/125000)⟩, ⟨138, true, (57523/500000)⟩, ⟨29, true, (7003/62500)⟩, ⟨156, true, (13569/40000)⟩, ⟨489, true, (175799/500000)⟩, ⟨258, true, (23739/62500)⟩, ⟨89, true, (446249/1000000)⟩, ⟨78, true, (11951/31250)⟩, ⟨15, true, (14081/40000)⟩, ⟨48, true, (349703/1000000)⟩, ⟨13, true, (177423/500000)⟩, ⟨249, true, (177017/250000)⟩, ⟨17, true, (6641/40000)⟩, ⟨247, false, (623313/1000000)⟩, ⟨37, true, (372967/1000000)⟩, ⟨378, true, (100611/1000000)⟩, ⟨69, true, (183823/1000000)⟩, ⟨16, true, (84423/500000)⟩, ⟨236, true, (63257/500000)⟩, ⟨245, true, (188927/500000)⟩, ⟨456, true, (95927/500000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 29, 33, 34, 36, 37, 38, 39, 41, 43, 44, 45, 50, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 82, [36, 11, 70], ⟨123, true, (18219/50000)⟩⟩, ⟨.polynomial 50, [6, 15, 61], ⟨259, true, (364259/1000000)⟩⟩, ⟨.polynomial 51, [13, 78, 14], ⟨128, true, (5488/15625)⟩⟩, ⟨.polynomial 54, [65, 11, 7], ⟨158, true, (16331/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [60, 74, 39, 90, 29, 37, 8], ⟨678, true, (152057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [61, 75, 40, 91, 29, 23, 20], ⟨689, true, (169469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [61, 16, 40, 92, 33, 79, 28], ⟨468, true, (4093/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [60, 69, 37, 90, 95, 84, 18], ⟨267, true, (25077/250000)⟩⟩]
def state71 : List Endpoint := [⟨267, true, (25077/250000)⟩, ⟨468, true, (4093/25000)⟩, ⟨689, true, (169469/1000000)⟩, ⟨678, true, (152057/1000000)⟩, ⟨158, true, (16331/40000)⟩, ⟨128, true, (5488/15625)⟩, ⟨259, true, (364259/1000000)⟩, ⟨123, true, (18219/50000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 70, 38, 91, 11, 83, 82], ⟨347, true, (99823/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [61, 69, 16, 92, 99, 46, 38], ⟨247, true, (359363/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [62, 70, 17, 93, 37, 77, 32], ⟨478, true, (165611/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [62, 23, 92, 46, 102, 10, 91], ⟨236, true, (126517/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [61, 25, 89, 0, 101, 40, 38], ⟨16, true, (168861/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [62, 26, 90, 1, 52, 45, 96], ⟨67, true, (137421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [63, 27, 91, 2, 34, 16, 15], ⟨69, true, (183843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [63, 85, 26, 3, 5, 6, 80], ⟨467, true, (76971/500000)⟩⟩]
def state72 : List Endpoint := [⟨467, true, (76971/500000)⟩, ⟨69, true, (183843/1000000)⟩, ⟨67, true, (137421/1000000)⟩, ⟨16, true, (168861/1000000)⟩, ⟨236, true, (126517/1000000)⟩, ⟨478, true, (165611/1000000)⟩, ⟨247, true, (359363/1000000)⟩, ⟨347, true, (99823/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [64, 86, 27, 4, 39, 87, 12], ⟨568, true, (193853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 87, 28, 5, 31, 86, 76], ⟨679, true, (20183/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [65, 56, 95, 96, 47, 16], ⟨269, true, (144531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 36, 30, 97, 99, 92, 38], ⟨368, true, (95339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [51, 4, 12, 98, 36, 84, 79], ⟨169, true, (128609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 84, 35, 11, 101, 94, 39], ⟨378, true, (12577/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [66, 84, 87, 90, 25, 109, 50], ⟨37, true, (372989/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [66, 81, 86, 12, 102, 20, 39], ⟨127, true, (197571/1000000)⟩⟩]
def state73 : List Endpoint := [⟨127, true, (197571/1000000)⟩, ⟨37, true, (372989/1000000)⟩, ⟨378, true, (12577/125000)⟩, ⟨169, true, (128609/1000000)⟩, ⟨368, true, (95339/1000000)⟩, ⟨269, true, (144531/1000000)⟩, ⟨679, true, (20183/200000)⟩, ⟨568, true, (193853/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨127, true, (197571/1000000)⟩, ⟨37, true, (372989/1000000)⟩, ⟨378, true, (12577/125000)⟩, ⟨169, true, (128609/1000000)⟩, ⟨368, true, (95339/1000000)⟩, ⟨269, true, (144531/1000000)⟩, ⟨679, true, (20183/200000)⟩, ⟨568, true, (193853/1000000)⟩, ⟨69, true, (183843/1000000)⟩, ⟨67, true, (137421/1000000)⟩, ⟨16, true, (168861/1000000)⟩, ⟨236, true, (126517/1000000)⟩, ⟨478, true, (165611/1000000)⟩, ⟨347, true, (99823/500000)⟩, ⟨267, true, (25077/250000)⟩, ⟨468, true, (4093/25000)⟩, ⟨689, true, (169469/1000000)⟩, ⟨678, true, (152057/1000000)⟩, ⟨18, true, (93803/250000)⟩, ⟨257, true, (24417/200000)⟩, ⟨56, true, (162049/1000000)⟩, ⟨578, true, (131389/1000000)⟩, ⟨346, true, (74637/500000)⟩, ⟨369, true, (2703/20000)⟩, ⟨126, true, (72433/500000)⟩, ⟨168, true, (56683/500000)⟩, ⟨129, true, (115987/1000000)⟩, ⟨156, true, (13569/40000)⟩, ⟨15, true, (14081/40000)⟩, ⟨27, true, (69237/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6131949493/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 24, 29, 30, 32, 33, 34, 35, 36, 40, 45, 50, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [31, 47, 49, 21, 28, 18, 69], ⟨17, true, (4151/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [32, 48, 50, 22, 28, 26, 4], ⟨167, true, (146751/1000000)⟩⟩, ⟨.polynomial 60, [16, 8], ⟨249, true, (708073/1000000)⟩⟩, ⟨.polynomial 61, [76, 13, 62], ⟨13, true, (354861/1000000)⟩⟩, ⟨.polynomial 62, [75, 72, 19], ⟨48, true, (8743/25000)⟩⟩, ⟨.polynomial 63, [75, 4, 56], ⟨15, true, (8801/25000)⟩⟩, ⟨.polynomial 64, [26, 74, 13], ⟨58, true, (224451/500000)⟩⟩, ⟨.polynomial 65, [16, 75, 24], ⟨78, true, (191239/500000)⟩⟩]
def state74 : List Endpoint := [⟨78, true, (191239/500000)⟩, ⟨58, true, (224451/500000)⟩, ⟨15, true, (8801/25000)⟩, ⟨48, true, (8743/25000)⟩, ⟨13, true, (354861/1000000)⟩, ⟨249, true, (708073/1000000)⟩, ⟨167, true, (146751/1000000)⟩, ⟨17, true, (4151/25000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 83, [76, 16, 24], ⟨89, true, (55789/125000)⟩⟩, ⟨.polynomial 84, [20, 33, 68], ⟨123, true, (364383/1000000)⟩⟩, ⟨.polynomial 66, [21, 15, 33], ⟨239, true, (203099/500000)⟩⟩, ⟨.polynomial 67, [30, 11, 62], ⟨125, true, (25791/62500)⟩⟩, ⟨.polynomial 68, [76, 75, 19], ⟨258, true, (379853/1000000)⟩⟩, ⟨.polynomial 70, [27, 76, 30], ⟨278, true, (69073/200000)⟩⟩, ⟨.polynomial 71, [77, 19, 30], ⟨289, true, (407/1000)⟩⟩, ⟨.polynomial 1, [28, 73, 67], ⟨349, true, (192823/500000)⟩⟩]
def state75 : List Endpoint := [⟨349, true, (192823/500000)⟩, ⟨289, true, (407/1000)⟩, ⟨278, true, (69073/200000)⟩, ⟨258, true, (379853/1000000)⟩, ⟨125, true, (25791/62500)⟩, ⟨239, true, (203099/500000)⟩, ⟨123, true, (364383/1000000)⟩, ⟨89, true, (55789/125000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 72, [28, 68, 63], ⟨489, true, (351611/1000000)⟩⟩, ⟨.polynomial 73, [68, 47, 15], ⟨156, true, (67849/200000)⟩⟩, ⟨.polynomial 2, [94, 44, 93, 15, 53], ⟨29, true, (2241/20000)⟩⟩, ⟨.polynomial 6, [9, 80, 86, 81, 58], ⟨138, true, (115049/1000000)⟩⟩, ⟨.polynomial 75, [87, 4, 9, 81, 59], ⟨389, true, (111579/1000000)⟩⟩, ⟨.polynomial 13, [2, 74, 90, 18, 64], ⟨129, true, (28997/250000)⟩⟩, ⟨.polynomial 85, [91, 5, 13, 75, 65], ⟨189, true, (187779/1000000)⟩⟩, ⟨.polynomial 14, [20, 70, 8, 75, 56], ⟨279, true, (149181/1000000)⟩⟩]
def state76 : List Endpoint := [⟨279, true, (149181/1000000)⟩, ⟨189, true, (187779/1000000)⟩, ⟨129, true, (28997/250000)⟩, ⟨389, true, (111579/1000000)⟩, ⟨138, true, (115049/1000000)⟩, ⟨29, true, (2241/20000)⟩, ⟨156, true, (67849/200000)⟩, ⟨489, true, (351611/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 78, [84, 92, 6, 96, 83, 17, 64], ⟨356, true, (81499/500000)⟩⟩, ⟨.polynomial 79, [84, 12, 29, 13, 5, 89, 63], ⟨168, true, (28343/250000)⟩⟩, ⟨.polynomial 21, [86, 100, 20, 37, 22, 90, 72], ⟨126, true, (144871/1000000)⟩⟩, ⟨.polynomial 27, [80, 38, 5, 49, 24, 86, 62], ⟨369, true, (27031/200000)⟩⟩, ⟨.polynomial 80, [98, 11, 20, 83, 21, 80, 71], ⟨578, true, (65701/500000)⟩⟩, ⟨.polynomial 86, [21, 79, 76, 23, 20, 80, 61], ⟨79, true, (132897/1000000)⟩⟩, ⟨.polynomial 31, [106, 79, 27, 100, 11, 87, 73], ⟨257, true, (61043/500000)⟩⟩, ⟨.polynomial 34, [97, 78, 84, 17, 9, 43, 65], ⟨178, true, (1839/10000)⟩⟩]
def state77 : List Endpoint := [⟨178, true, (1839/10000)⟩, ⟨257, true, (61043/500000)⟩, ⟨79, true, (132897/1000000)⟩, ⟨578, true, (65701/500000)⟩, ⟨369, true, (27031/200000)⟩, ⟨126, true, (144871/1000000)⟩, ⟨168, true, (28343/250000)⟩, ⟨356, true, (81499/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨178, true, (1839/10000)⟩, ⟨257, true, (61043/500000)⟩, ⟨79, true, (132897/1000000)⟩, ⟨578, true, (65701/500000)⟩, ⟨369, true, (27031/200000)⟩, ⟨126, true, (144871/1000000)⟩, ⟨168, true, (28343/250000)⟩, ⟨356, true, (81499/500000)⟩, ⟨279, true, (149181/1000000)⟩, ⟨189, true, (187779/1000000)⟩, ⟨389, true, (111579/1000000)⟩, ⟨29, true, (2241/20000)⟩, ⟨489, true, (351611/1000000)⟩, ⟨89, true, (55789/125000)⟩, ⟨78, true, (191239/500000)⟩, ⟨15, true, (8801/25000)⟩, ⟨48, true, (8743/25000)⟩, ⟨17, true, (4151/25000)⟩, ⟨37, true, (372989/1000000)⟩, ⟨378, true, (12577/125000)⟩, ⟨69, true, (183843/1000000)⟩, ⟨16, true, (168861/1000000)⟩, ⟨236, true, (126517/1000000)⟩, ⟨27, true, (69237/500000)⟩, ⟨589, false, (43416681707/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 23, 24, 26, 27, 31, 33, 34, 40, 42, 43, 61, 63, 64, 65, 68, 69, 70, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 93, 95, 96, 97, 99, 100, 101, 102, 103, 105, 106, 109] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 81, [55, 20, 4], ⟨39, true, (205999/500000)⟩⟩, ⟨.polynomial 43, [54, 3, 38], ⟨59, true, (318897/1000000)⟩⟩, ⟨.polynomial 44, [23, 53, 8], ⟨18, true, (375233/1000000)⟩⟩, ⟨.polynomial 82, [25, 8, 48], ⟨123, true, (91097/250000)⟩⟩, ⟨.polynomial 50, [5, 12, 41], ⟨259, true, (364267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [39, 50, 26, 60, 19, 24, 5], ⟨678, true, (152069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [40, 51, 27, 61, 19, 16, 15], ⟨689, true, (42371/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [40, 11, 27, 62, 23, 53, 19], ⟨468, true, (81863/500000)⟩⟩]
def state78 : List Endpoint := [⟨468, true, (81863/500000)⟩, ⟨689, true, (42371/250000)⟩, ⟨678, true, (152069/1000000)⟩, ⟨259, true, (364267/1000000)⟩, ⟨123, true, (91097/250000)⟩, ⟨18, true, (375233/1000000)⟩, ⟨59, true, (318897/1000000)⟩, ⟨39, true, (205999/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [40, 47, 25, 61, 64, 56, 13], ⟨267, true, (100309/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [40, 46, 11, 62, 25, 52, 21], ⟨478, true, (33123/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [40, 16, 61, 31, 67, 6, 60], ⟨236, true, (63259/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [40, 18, 59, 0, 34, 29, 64], ⟨67, true, (8589/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [41, 19, 60, 1, 23, 11, 10], ⟨69, true, (3677/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [41, 58, 18, 2, 21, 57, 49], ⟨679, true, (25229/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [38, 49, 51, 17, 29, 11, 66], ⟨17, true, (41511/250000)⟩⟩, ⟨.polynomial 60, [6, 1], ⟨249, true, (28323/40000)⟩⟩]
def state79 : List Endpoint := [⟨249, true, (28323/40000)⟩, ⟨17, true, (41511/250000)⟩, ⟨679, true, (25229/250000)⟩, ⟨69, true, (3677/20000)⟩, ⟨67, true, (8589/62500)⟩, ⟨236, true, (63259/500000)⟩, ⟨478, true, (33123/200000)⟩, ⟨267, true, (100309/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨249, true, (28323/40000)⟩, ⟨17, true, (41511/250000)⟩, ⟨69, true, (3677/20000)⟩, ⟨67, true, (8589/62500)⟩, ⟨478, true, (33123/200000)⟩, ⟨468, true, (81863/500000)⟩, ⟨689, true, (42371/250000)⟩, ⟨678, true, (152069/1000000)⟩, ⟨259, true, (364267/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 3, 4, 6, 8, 9, 10, 11, 41, 42, 43, 47, 51, 53, 54, 55, 56, 57, 58, 59, 63, 64, 65, 67, 69, 70] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 62, [26, 24, 5], ⟨48, true, (174863/500000)⟩⟩, ⟨.polynomial 63, [26, 2, 17], ⟨15, true, (88011/250000)⟩⟩, ⟨.polynomial 65, [5, 26, 9], ⟨78, true, (382493/1000000)⟩⟩, ⟨.polynomial 83, [27, 5, 9], ⟨89, true, (223167/500000)⟩⟩, ⟨.polynomial 72, [8, 21, 17], ⟨489, true, (70323/200000)⟩⟩, ⟨.polynomial 4, [28, 13, 5, 27, 16], ⟨269, true, (144533/1000000)⟩⟩, ⟨.polynomial 86, [3, 21, 19, 4, 2, 22, 15], ⟨79, true, (66451/500000)⟩⟩, ⟨.polynomial 52, [28, 1, 13], ⟨289, true, (407017/1000000)⟩⟩]
def state80 : List Endpoint := [⟨289, true, (407017/1000000)⟩, ⟨79, true, (66451/500000)⟩, ⟨269, true, (144533/1000000)⟩, ⟨489, true, (70323/200000)⟩, ⟨89, true, (223167/500000)⟩, ⟨78, true, (382493/1000000)⟩, ⟨15, true, (88011/250000)⟩, ⟨48, true, (174863/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [20, 22, 1, 33, 7, 28, 3], ⟨478, true, (165617/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [19, 22, 26, 0, 9, 1], ⟨279, true, (2331/15625)⟩⟩]
def state81 : List Endpoint := [⟨279, true, (2331/15625)⟩, ⟨478, true, (165617/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-174863/500000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-28323/40000),[])]
def factor2 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-70323/200000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-2331/15625),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (174863/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((174863/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (28323/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((28323/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (70323/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((70323/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (2331/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((2331/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(220939/500000)), ((545223/1000000),(220/251)), ((473231/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((272689/1000000),(161721/250000)), ((7327/12500),(220/251)), ((715409/1000000),1), ((31/251),(103087/200000)), ((31/251),(239699/500000)), ((781613/1000000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(473231/1000000)⟩, ⟨0,11,false,(526769/1000000)⟩, ⟨1,12,false,(239699/500000)⟩, ⟨1,13,true,(768691/1000000)⟩, ⟨2,11,false,(103087/200000)⟩, ⟨3,13,true,(781613/1000000)⟩, ⟨4,8,true,(272689/1000000)⟩, ⟨5,9,true,(7327/12500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppmmpmpm.Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmmpmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppmmpmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-95703634997/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4541769348071/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2147527607/40000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-43335259/787512500))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-173688958303/1568750000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1093313267/20000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-162308653/5000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17670672537/125000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-755904844693/25100000000000))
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

def seeds : List Endpoint := [⟨589, false, (43279269247/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨138, false, (34117744253651/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (556802170829/3137500000000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (446564107/1575025000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (78860209803763/251000000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43279269247/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43279269247/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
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
    cap_seed hs (4,8,9) false (43794402571/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43794402571/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (6217327789/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((6217327789/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (130469379/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((130469379/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (34117744253651/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((34117744253651/50200000000000))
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
    cap_seed hs (3,4,9) true (51938619837/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51938619837/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (171755320012749/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((171755320012749/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (52498789589/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52498789589/63001000000))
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
    cap_seed hs (0,3,9) true (26065097919/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26065097919/31500500000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,7) true (556802170829/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-556802170829/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (120530621/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-120530621/251000000))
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (6309142571/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-6309142571/12500000000))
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
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (446564107/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-446564107/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (2101204857/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2101204857/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (78860209803763/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-78860209803763/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 0 5 1 7
def clause : Clause := [[(-1,[15, 789]), (-1,[157, 89]), (1,[17, 589]), (-1,[57, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := earSupportTerms (9,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 5 1 0 7 8 9
def clause : Clause := [[(-1,[78, 159]), (-1,[789, 15]), (-1,[89, 157]), (1,[79, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [63, 60, 43], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [53, 47, 38], ⟨349, true, (181733/500000)⟩⟩, ⟨.polynomial 2, [89, 60, 87, 64, 14], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [66, 62, 65, 63, 16], ⟨269, true, (66119/500000)⟩⟩, ⟨.polynomial 4, [85, 52, 83, 54, 29], ⟨356, true, (9419/62500)⟩⟩, ⟨.polynomial 5, [72, 56, 70, 58, 12], ⟨234, true, (103887/1000000)⟩⟩, ⟨.polynomial 5, [73, 57, 71, 59, 23], ⟨138, true, (5349/50000)⟩⟩, ⟨.polynomial 6, [1, 43, 69, 58, 16], ⟨248, true, (56723/500000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (56723/500000)⟩, ⟨138, true, (5349/50000)⟩, ⟨234, true, (103887/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨269, true, (66119/500000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨349, true, (181733/500000)⟩, ⟨245, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [72, 44, 0, 46, 19], ⟨148, true, (98387/500000)⟩⟩, ⟨.polynomial 8, [90, 53, 83, 63, 17], ⟨45, true, (210537/1000000)⟩⟩, ⟨.polynomial 9, [91, 44, 83, 60, 31], ⟨357, true, (9419/62500)⟩⟩, ⟨.polynomial 10, [91, 55, 85, 64, 19], ⟨14, true, (3776/15625)⟩⟩, ⟨.polynomial 11, [0, 46, 86, 51, 18], ⟨17, true, (46577/500000)⟩⟩, ⟨.polynomial 12, [83, 51, 82, 4, 36], ⟨189, true, (127679/1000000)⟩⟩, ⟨.polynomial 13, [78, 48, 75, 53, 20], ⟨127, true, (37723/250000)⟩⟩, ⟨.polynomial 14, [68, 50, 63, 59, 23], ⟨146, true, (182457/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (182457/1000000)⟩, ⟨127, true, (37723/250000)⟩, ⟨189, true, (127679/1000000)⟩, ⟨17, true, (46577/500000)⟩, ⟨14, true, (3776/15625)⟩, ⟨357, true, (9419/62500)⟩, ⟨45, true, (210537/1000000)⟩, ⟨148, true, (98387/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [13, 54, 85, 78, 38], ⟨129, true, (112019/1000000)⟩⟩, ⟨.polynomial 16, [79, 45, 72, 54, 21], ⟨279, true, (65087/500000)⟩⟩, ⟨.polynomial 17, [46, 8, 54, 91, 55, 90, 38], ⟨478, true, (108933/1000000)⟩⟩, ⟨.polynomial 18, [57, 103, 2, 95, 81, 90, 31], ⟨69, true, (921/8000)⟩⟩, ⟨.polynomial 19, [74, 7, 64, 98, 73, 93, 28], ⟨47, true, (152887/1000000)⟩⟩, ⟨.polynomial 20, [59, 104, 4, 96, 83, 91, 33], ⟨89, true, (28617/100000)⟩⟩, ⟨.polynomial 21, [75, 90, 6, 99, 70, 97, 41], ⟨346, true, (58151/500000)⟩⟩, ⟨.polynomial 22, [103, 83, 71, 109, 102, 84, 39], ⟨16, true, (97733/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (97733/1000000)⟩, ⟨346, true, (58151/500000)⟩, ⟨89, true, (28617/100000)⟩, ⟨47, true, (152887/1000000)⟩, ⟨69, true, (921/8000)⟩, ⟨478, true, (108933/1000000)⟩, ⟨279, true, (65087/500000)⟩, ⟨129, true, (112019/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [74, 108, 98, 90, 104, 84, 50], ⟨126, true, (11561/100000)⟩⟩, ⟨.polynomial 24, [78, 21, 73, 87, 2, 8, 39], ⟨146, true, (46837/250000)⟩⟩, ⟨.polynomial 25, [112, 74, 86, 106, 110, 76, 41], ⟨56, true, (138693/1000000)⟩⟩, ⟨.polynomial 26, [103, 20, 95, 80, 102, 75, 52], ⟨468, true, (61027/500000)⟩⟩, ⟨.polynomial 27, [1, 21, 96, 78, 100, 76, 53], ⟨568, true, (6867/50000)⟩⟩, ⟨.polynomial 28, [28, 77, 89, 82, 92, 79, 44], ⟨456, true, (183691/1000000)⟩⟩, ⟨.polynomial 29, [68, 96, 13, 7, 92, 78, 42], ⟨369, true, (118103/1000000)⟩⟩, ⟨.polynomial 30, [23, 0, 67, 97, 93, 78, 41], ⟨346, true, (4741/40000)⟩⟩]
def state3 : List Endpoint := [⟨346, true, (4741/40000)⟩, ⟨369, true, (118103/1000000)⟩, ⟨456, true, (183691/1000000)⟩, ⟨568, true, (6867/50000)⟩, ⟨468, true, (61027/500000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨146, true, (46837/250000)⟩, ⟨126, true, (11561/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [113, 70, 106, 30, 112, 72, 40], ⟨49, true, (158261/500000)⟩⟩, ⟨.polynomial 32, [120, 65, 0, 93, 30, 3, 44], ⟨56, true, (14403/100000)⟩⟩, ⟨.polynomial 33, [121, 65, 96, 107, 31, 76, 56], ⟨257, true, (7507/62500)⟩⟩, ⟨.polynomial 34, [110, 66, 71, 108, 13, 77, 57], ⟨578, true, (94213/1000000)⟩⟩, ⟨.polynomial 35, [74, 93, 19, 8, 98, 66, 48], ⟨689, true, (59419/500000)⟩⟩, ⟨.polynomial 36, [101, 65, 75, 93, 20, 18, 48], ⟨178, true, (31257/200000)⟩⟩, ⟨.polynomial 37, [119, 67, 112, 84, 118, 69, 46], ⟨79, true, (2907/25000)⟩⟩, ⟨.polynomial 38, [113, 67, 73, 17, 112, 25, 39], ⟨17, true, (93797/1000000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (93797/1000000)⟩, ⟨79, true, (2907/25000)⟩, ⟨178, true, (31257/200000)⟩, ⟨689, true, (59419/500000)⟩, ⟨578, true, (94213/1000000)⟩, ⟨257, true, (7507/62500)⟩, ⟨56, true, (14403/100000)⟩, ⟨49, true, (158261/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [119, 16, 88], ⟨13, true, (283733/1000000)⟩⟩, ⟨.polynomial 40, [117, 109, 13], ⟨48, true, (154027/500000)⟩⟩, ⟨.polynomial 41, [21, 3, 79], ⟨49, true, (362167/1000000)⟩⟩, ⟨.polynomial 42, [116, 3, 77], ⟨15, true, (279797/1000000)⟩⟩, ⟨.polynomial 43, [10, 112, 15], ⟨58, true, (37437/100000)⟩⟩, ⟨.polynomial 44, [118, 6, 76], ⟨59, true, (7557/25000)⟩⟩, ⟨.polynomial 45, [22, 114, 76], ⟨18, true, (283733/1000000)⟩⟩, ⟨.polynomial 46, [115, 27, 10], ⟨89, true, (326963/1000000)⟩⟩]
def state5 : List Endpoint := [⟨89, true, (326963/1000000)⟩, ⟨18, true, (283733/1000000)⟩, ⟨59, true, (7557/25000)⟩, ⟨58, true, (37437/100000)⟩, ⟨15, true, (279797/1000000)⟩, ⟨49, true, (362167/1000000)⟩, ⟨48, true, (154027/500000)⟩, ⟨13, true, (283733/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨89, true, (326963/1000000)⟩, ⟨18, true, (283733/1000000)⟩, ⟨59, true, (7557/25000)⟩, ⟨58, true, (37437/100000)⟩, ⟨15, true, (279797/1000000)⟩, ⟨49, true, (362167/1000000)⟩, ⟨48, true, (154027/500000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨17, true, (93797/1000000)⟩, ⟨79, true, (2907/25000)⟩, ⟨178, true, (31257/200000)⟩, ⟨689, true, (59419/500000)⟩, ⟨578, true, (94213/1000000)⟩, ⟨257, true, (7507/62500)⟩, ⟨56, true, (14403/100000)⟩, ⟨346, true, (4741/40000)⟩, ⟨369, true, (118103/1000000)⟩, ⟨456, true, (183691/1000000)⟩, ⟨568, true, (6867/50000)⟩, ⟨146, true, (46837/250000)⟩, ⟨126, true, (11561/100000)⟩, ⟨478, true, (108933/1000000)⟩, ⟨279, true, (65087/500000)⟩, ⟨129, true, (112019/1000000)⟩, ⟨127, true, (37723/250000)⟩, ⟨189, true, (127679/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨248, true, (56723/500000)⟩, ⟨138, true, (5349/50000)⟩, ⟨356, true, (9419/62500)⟩, ⟨269, true, (66119/500000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨349, true, (181733/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (78860209803763/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 29, 30, 31, 33, 34, 37, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 101, 102, 104, 105, 108, 110, 111, 112, 113, 114, 116, 117, 121, 124, 125, 126, 127, 129, 130, 132, 133, 134, 135, 136] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [87, 30, 16], ⟨239, true, (343341/1000000)⟩⟩, ⟨.polynomial 48, [85, 83, 18], ⟨245, true, (369691/1000000)⟩⟩, ⟨.polynomial 49, [45, 24, 67], ⟨247, false, (653321/1000000)⟩⟩, ⟨.polynomial 50, [16, 27, 67], ⟨125, true, (91001/250000)⟩⟩, ⟨.polynomial 51, [86, 85, 22], ⟨258, true, (16167/50000)⟩⟩, ⟨.polynomial 52, [18, 27, 67], ⟨259, true, (171643/500000)⟩⟩, ⟨.polynomial 53, [26, 87, 67], ⟨128, true, (30161/100000)⟩⟩, ⟨.polynomial 54, [88, 37, 18], ⟨289, true, (86019/250000)⟩⟩]
def state6 : List Endpoint := [⟨289, true, (86019/250000)⟩, ⟨128, true, (30161/100000)⟩, ⟨259, true, (171643/500000)⟩, ⟨258, true, (16167/50000)⟩, ⟨125, true, (91001/250000)⟩, ⟨247, false, (653321/1000000)⟩, ⟨245, true, (369691/1000000)⟩, ⟨239, true, (343341/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [29, 73, 67], ⟨489, true, (294933/1000000)⟩⟩, ⟨.polynomial 56, [73, 21, 19], ⟨158, true, (171749/500000)⟩⟩, ⟨.polynomial 57, [110, 7], ⟨27, true, (100821/1000000)⟩⟩, ⟨.polynomial 58, [15, 47], ⟨16, true, (102869/1000000)⟩⟩, ⟨.polynomial 59, [14, 46], ⟨69, true, (25591/200000)⟩⟩, ⟨.polynomial 60, [84], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [72, 29, 105, 108, 18, 90, 85], ⟨156, true, (153771/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 30, 106, 109, 105, 41, 85], ⟨567, true, (49747/500000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (49747/500000)⟩, ⟨156, true, (153771/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨69, true, (25591/200000)⟩, ⟨16, true, (102869/1000000)⟩, ⟨27, true, (100821/1000000)⟩, ⟨158, true, (171749/500000)⟩, ⟨489, true, (294933/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [72, 90, 4, 110, 16, 88, 41], ⟨689, true, (65427/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [72, 33, 4, 111, 23, 94, 8], ⟨468, true, (14639/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 82, 26, 108, 114, 97, 96], ⟨347, true, (200637/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [71, 83, 27, 109, 111, 94, 47], ⟨378, true, (94969/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [72, 84, 28, 110, 23, 10], ⟨578, true, (20231/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 83, 30, 111, 121, 19, 104], ⟨247, true, (22091/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [73, 84, 31, 112, 119, 104, 52], ⟨267, true, (98529/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [74, 85, 32, 113, 29, 92, 14], ⟨478, true, (75879/500000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (75879/500000)⟩, ⟨267, true, (98529/1000000)⟩, ⟨247, true, (22091/62500)⟩, ⟨578, true, (20231/200000)⟩, ⟨378, true, (94969/1000000)⟩, ⟨347, true, (200637/1000000)⟩, ⟨468, true, (14639/100000)⟩, ⟨689, true, (65427/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 7, 11, 112, 125, 110, 23], ⟨236, true, (59781/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [72, 54, 107, 0, 123, 32, 29], ⟨16, true, (146217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [73, 55, 108, 1, 15, 119, 116], ⟨67, true, (117537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [73, 101, 47, 2, 25, 106, 98], ⟨456, true, (37273/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [74, 102, 48, 3, 6, 9, 95], ⟨467, true, (29711/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [75, 103, 49, 4, 112, 61, 95], ⟨469, true, (176137/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [76, 104, 50, 5, 25, 105, 20], ⟨568, true, (170837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [77, 105, 51, 6, 111, 11, 41], ⟨678, true, (16501/125000)⟩⟩]
def state9 : List Endpoint := [⟨678, true, (16501/125000)⟩, ⟨568, true, (170837/1000000)⟩, ⟨469, true, (176137/500000)⟩, ⟨467, true, (29711/200000)⟩, ⟨456, true, (37273/200000)⟩, ⟨67, true, (117537/1000000)⟩, ⟨16, true, (146217/1000000)⟩, ⟨236, true, (59781/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨678, true, (16501/125000)⟩, ⟨568, true, (170837/1000000)⟩, ⟨469, true, (176137/500000)⟩, ⟨467, true, (29711/200000)⟩, ⟨456, true, (37273/200000)⟩, ⟨67, true, (117537/1000000)⟩, ⟨16, true, (146217/1000000)⟩, ⟨236, true, (59781/500000)⟩, ⟨478, true, (75879/500000)⟩, ⟨267, true, (98529/1000000)⟩, ⟨578, true, (20231/200000)⟩, ⟨347, true, (200637/1000000)⟩, ⟨468, true, (14639/100000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (153771/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨289, true, (86019/250000)⟩, ⟨128, true, (30161/100000)⟩, ⟨259, true, (171643/500000)⟩, ⟨125, true, (91001/250000)⟩, ⟨247, false, (653321/1000000)⟩, ⟨18, true, (283733/1000000)⟩, ⟨59, true, (7557/25000)⟩, ⟨15, true, (279797/1000000)⟩, ⟨49, true, (362167/1000000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨257, true, (7507/62500)⟩, ⟨56, true, (14403/100000)⟩, ⟨369, true, (118103/1000000)⟩, ⟨146, true, (46837/250000)⟩, ⟨126, true, (11561/100000)⟩, ⟨279, true, (65087/500000)⟩, ⟨129, true, (112019/1000000)⟩, ⟨189, true, (127679/1000000)⟩, ⟨248, true, (56723/500000)⟩, ⟨138, true, (5349/50000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (78860209803763/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 24, 25, 26, 28, 29, 33, 34, 36, 37, 39, 45, 46, 48, 51, 52, 54, 55, 57, 59, 60, 63, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 75, 30, 7, 31, 74, 61], ⟨679, true, (49119/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [49, 76, 31, 8, 17, 74, 34], ⟨689, true, (134661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [49, 6, 84, 86, 38, 26, 24], ⟨69, true, (4137/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [50, 7, 85, 87, 88, 22], ⟨126, true, (29517/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [51, 8, 86, 88, 87, 22], ⟨269, true, (5639/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 34, 1, 89, 91, 83, 40], ⟨368, true, (94483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [26, 9, 15, 90, 38, 73, 67], ⟨169, true, (1003/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [48, 72, 75, 78, 105, 104, 103], ⟨27, true, (140711/1000000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (140711/1000000)⟩, ⟨169, true, (1003/8000)⟩, ⟨368, true, (94483/1000000)⟩, ⟨269, true, (5639/40000)⟩, ⟨126, true, (29517/250000)⟩, ⟨69, true, (4137/25000)⟩, ⟨689, true, (134661/1000000)⟩, ⟨679, true, (49119/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 73, 76, 79, 102, 101, 33], ⟨37, true, (334657/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [48, 69, 75, 17, 43, 54], ⟨247, false, (626791/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [49, 70, 76, 18, 95, 27, 42], ⟨127, true, (189923/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [50, 71, 77, 19, 94, 27], ⟨279, true, (434/3125)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [49, 72, 75, 22, 35, 33, 100], ⟨17, true, (144109/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [50, 73, 76, 23, 27, 75, 6], ⟨167, true, (126811/1000000)⟩⟩, ⟨.polynomial 61, [112, 61], ⟨25, true, (8789/50000)⟩⟩, ⟨.polynomial 62, [82, 54], ⟨189, true, (87071/500000)⟩⟩]
def state11 : List Endpoint := [⟨189, true, (87071/500000)⟩, ⟨25, true, (8789/50000)⟩, ⟨167, true, (126811/1000000)⟩, ⟨17, true, (144109/1000000)⟩, ⟨279, true, (434/3125)⟩, ⟨127, true, (189923/1000000)⟩, ⟨247, false, (626791/1000000)⟩, ⟨37, true, (334657/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [25, 15], ⟨249, true, (703617/1000000)⟩⟩, ⟨.polynomial 64, [109, 23, 92], ⟨13, true, (332217/1000000)⟩⟩, ⟨.polynomial 65, [108, 105, 30], ⟨48, true, (33239/100000)⟩⟩, ⟨.polynomial 66, [108, 6, 84], ⟨15, true, (330109/1000000)⟩⟩, ⟨.polynomial 67, [47, 107, 21], ⟨58, true, (407867/1000000)⟩⟩, ⟨.polynomial 68, [26, 108, 21], ⟨78, true, (68509/200000)⟩⟩, ⟨.polynomial 69, [29, 18, 97], ⟨123, true, (33063/100000)⟩⟩, ⟨.polynomial 70, [30, 18, 51], ⟨239, true, (4733/12500)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (4733/12500)⟩, ⟨123, true, (33063/100000)⟩, ⟨78, true, (68509/200000)⟩, ⟨58, true, (407867/1000000)⟩, ⟨15, true, (330109/1000000)⟩, ⟨48, true, (33239/100000)⟩, ⟨13, true, (332217/1000000)⟩, ⟨249, true, (703617/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [108, 106, 28], ⟨245, true, (74473/200000)⟩⟩, ⟨.polynomial 71, [51, 14, 90], ⟨125, true, (80607/200000)⟩⟩, ⟨.polynomial 72, [108, 107, 27], ⟨258, true, (356837/1000000)⟩⟩, ⟨.polynomial 73, [53, 15, 90], ⟨259, true, (43999/125000)⟩⟩, ⟨.polynomial 74, [37, 109, 28], ⟨278, true, (323537/1000000)⟩⟩, ⟨.polynomial 75, [110, 24, 27], ⟨289, true, (92159/250000)⟩⟩, ⟨.polynomial 1, [41, 104, 96], ⟨349, true, (386637/1000000)⟩⟩, ⟨.polynomial 76, [39, 97, 91], ⟨489, true, (168879/500000)⟩⟩]
def state13 : List Endpoint := [⟨489, true, (168879/500000)⟩, ⟨349, true, (386637/1000000)⟩, ⟨289, true, (92159/250000)⟩, ⟨278, true, (323537/1000000)⟩, ⟨259, true, (43999/125000)⟩, ⟨258, true, (356837/1000000)⟩, ⟨125, true, (80607/200000)⟩, ⟨245, true, (74473/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨489, true, (168879/500000)⟩, ⟨349, true, (386637/1000000)⟩, ⟨289, true, (92159/250000)⟩, ⟨278, true, (323537/1000000)⟩, ⟨259, true, (43999/125000)⟩, ⟨258, true, (356837/1000000)⟩, ⟨125, true, (80607/200000)⟩, ⟨245, true, (74473/200000)⟩, ⟨239, true, (4733/12500)⟩, ⟨123, true, (33063/100000)⟩, ⟨78, true, (68509/200000)⟩, ⟨58, true, (407867/1000000)⟩, ⟨15, true, (330109/1000000)⟩, ⟨48, true, (33239/100000)⟩, ⟨13, true, (332217/1000000)⟩, ⟨249, true, (703617/1000000)⟩, ⟨189, true, (87071/500000)⟩, ⟨25, true, (8789/50000)⟩, ⟨167, true, (126811/1000000)⟩, ⟨17, true, (144109/1000000)⟩, ⟨247, false, (626791/1000000)⟩, ⟨37, true, (334657/1000000)⟩, ⟨27, true, (140711/1000000)⟩, ⟨368, true, (94483/1000000)⟩, ⟨69, true, (4137/25000)⟩, ⟨679, true, (49119/500000)⟩, ⟨469, true, (176137/500000)⟩, ⟨16, true, (146217/1000000)⟩, ⟨236, true, (59781/500000)⟩, ⟨478, true, (75879/500000)⟩, ⟨468, true, (14639/100000)⟩, ⟨567, true, (49747/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨49, true, (362167/1000000)⟩, ⟨129, true, (112019/1000000)⟩, ⟨248, true, (56723/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 29, 31, 34, 38, 39, 40, 44, 45, 47, 56, 64, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 130, 131] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [63, 31, 18], ⟨156, true, (63861/200000)⟩⟩, ⟨.polynomial 78, [32, 62, 26], ⟨569, true, (72683/250000)⟩⟩, ⟨.polynomial 2, [94, 36, 93, 17, 47], ⟨29, true, (55157/500000)⟩⟩, ⟨.polynomial 79, [85, 18, 11, 38, 46], ⟨234, true, (7729/62500)⟩⟩, ⟨.polynomial 3, [84, 8, 19, 83, 50], ⟨269, true, (71733/500000)⟩⟩, ⟨.polynomial 5, [14, 80, 87, 81, 54], ⟨138, true, (22851/200000)⟩⟩, ⟨.polynomial 80, [88, 7, 14, 81, 55], ⟨389, true, (26959/250000)⟩⟩, ⟨.polynomial 6, [3, 7, 22, 82, 49], ⟨248, true, (65019/500000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (65019/500000)⟩, ⟨389, true, (26959/250000)⟩, ⟨138, true, (22851/200000)⟩, ⟨269, true, (71733/500000)⟩, ⟨234, true, (7729/62500)⟩, ⟨29, true, (55157/500000)⟩, ⟨569, true, (72683/250000)⟩, ⟨156, true, (63861/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [22, 73, 92, 84, 63], ⟨139, true, (182403/1000000)⟩⟩, ⟨.polynomial 14, [85, 8, 81, 79, 50], ⟨146, true, (204539/1000000)⟩⟩, ⟨.polynomial 15, [7, 75, 94, 25, 64], ⟨129, true, (115461/1000000)⟩⟩, ⟨.polynomial 16, [26, 70, 13, 75, 49], ⟨279, true, (35863/250000)⟩⟩, ⟨.polynomial 19, [89, 31, 82, 33, 88, 97, 53], ⟨47, true, (177783/1000000)⟩⟩, ⟨.polynomial 21, [89, 96, 3, 100, 85, 26, 64], ⟨346, true, (125623/1000000)⟩⟩, ⟨.polynomial 82, [88, 97, 13, 101, 86, 25, 65], ⟨356, true, (155467/1000000)⟩⟩, ⟨.polynomial 83, [87, 20, 38, 21, 9, 94, 63], ⟨168, true, (21751/200000)⟩⟩]
def state15 : List Endpoint := [⟨168, true, (21751/200000)⟩, ⟨356, true, (155467/1000000)⟩, ⟨346, true, (125623/1000000)⟩, ⟨47, true, (177783/1000000)⟩, ⟨279, true, (35863/250000)⟩, ⟨129, true, (115461/1000000)⟩, ⟨146, true, (204539/1000000)⟩, ⟨139, true, (182403/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [90, 106, 28, 44, 30, 95, 74], ⟨126, true, (136683/1000000)⟩⟩, ⟨.polynomial 28, [24, 89, 96, 93, 97, 91, 64], ⟨456, true, (195043/1000000)⟩⟩, ⟨.polynomial 84, [48, 9, 18, 90, 44, 12, 50], ⟨689, true, (5457/40000)⟩⟩, ⟨.polynomial 29, [84, 47, 8, 5, 34, 91, 64], ⟨369, true, (129263/1000000)⟩⟩, ⟨.polynomial 30, [12, 0, 20, 48, 35, 43, 63], ⟨346, true, (70549/500000)⟩⟩, ⟨.polynomial 85, [106, 21, 31, 88, 32, 85, 75], ⟨578, true, (30361/250000)⟩⟩, ⟨.polynomial 32, [114, 20, 55, 101, 19, 4, 66], ⟨56, true, (155519/1000000)⟩⟩, ⟨.polynomial 33, [115, 84, 38, 108, 20, 92, 77], ⟨257, true, (4879/40000)⟩⟩]
def state16 : List Endpoint := [⟨257, true, (4879/40000)⟩, ⟨56, true, (155519/1000000)⟩, ⟨578, true, (30361/250000)⟩, ⟨346, true, (70549/500000)⟩, ⟨369, true, (129263/1000000)⟩, ⟨689, true, (5457/40000)⟩, ⟨456, true, (195043/1000000)⟩, ⟨126, true, (136683/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [105, 83, 89, 27, 13, 53, 68], ⟨178, true, (176531/1000000)⟩⟩, ⟨.polynomial 37, [114, 85, 37, 96, 39, 86, 66], ⟨79, true, (2547/20000)⟩⟩, ⟨.polynomial 86, [114, 112, 5], ⟨34, true, (163549/500000)⟩⟩, ⟨.polynomial 87, [115, 51, 7], ⟨39, true, (387743/1000000)⟩⟩, ⟨.polynomial 41, [15, 2, 92], ⟨49, true, (398133/1000000)⟩⟩, ⟨.polynomial 44, [114, 3, 90], ⟨59, true, (6267/20000)⟩⟩, ⟨.polynomial 45, [57, 113, 14], ⟨18, true, (86993/250000)⟩⟩, ⟨.polynomial 46, [114, 55, 12], ⟨89, true, (78981/200000)⟩⟩]
def state17 : List Endpoint := [⟨89, true, (78981/200000)⟩, ⟨18, true, (86993/250000)⟩, ⟨59, true, (6267/20000)⟩, ⟨49, true, (398133/1000000)⟩, ⟨39, true, (387743/1000000)⟩, ⟨34, true, (163549/500000)⟩, ⟨79, true, (2547/20000)⟩, ⟨178, true, (176531/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 47, [60, 27, 12], ⟨239, true, (392291/1000000)⟩⟩, ⟨.polynomial 48, [113, 112, 15], ⟨245, true, (381043/1000000)⟩⟩, ⟨.polynomial 52, [10, 22, 95], ⟨259, true, (358427/1000000)⟩⟩, ⟨.polynomial 53, [18, 113, 19], ⟨128, true, (169219/500000)⟩⟩, ⟨.polynomial 54, [114, 31, 17], ⟨289, true, (372891/1000000)⟩⟩, ⟨.polynomial 56, [100, 15, 12], ⟨158, true, (15639/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [95, 110, 65, 126, 6, 31, 54], ⟨689, true, (15763/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [95, 19, 63, 127, 52, 114, 39], ⟨468, true, (78953/500000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (78953/500000)⟩, ⟨689, true, (15763/100000)⟩, ⟨158, true, (15639/40000)⟩, ⟨289, true, (372891/1000000)⟩, ⟨128, true, (169219/500000)⟩, ⟨259, true, (358427/1000000)⟩, ⟨245, true, (381043/1000000)⟩, ⟨239, true, (392291/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [94, 104, 14, 27, 127, 115, 33], ⟨378, true, (19233/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [94, 104, 60, 126, 14, 118, 117], ⟨347, true, (25307/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [94, 103, 16, 127, 134, 8, 57], ⟨247, true, (358523/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [95, 104, 17, 128, 133, 122, 38], ⟨267, true, (100111/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [96, 105, 18, 129, 57, 112, 44], ⟨478, true, (161221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [95, 6, 69, 128, 138, 127, 12], ⟨236, true, (31189/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [94, 31, 125, 0, 137, 60, 58], ⟨16, true, (161829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [95, 32, 126, 1, 69, 68, 132], ⟨67, true, (132697/1000000)⟩⟩]
def state19 : List Endpoint := [⟨67, true, (132697/1000000)⟩, ⟨16, true, (161829/1000000)⟩, ⟨236, true, (31189/250000)⟩, ⟨478, true, (161221/1000000)⟩, ⟨267, true, (100111/1000000)⟩, ⟨247, true, (358523/1000000)⟩, ⟨347, true, (25307/125000)⟩, ⟨378, true, (19233/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨67, true, (132697/1000000)⟩, ⟨16, true, (161829/1000000)⟩, ⟨236, true, (31189/250000)⟩, ⟨478, true, (161221/1000000)⟩, ⟨267, true, (100111/1000000)⟩, ⟨247, true, (358523/1000000)⟩, ⟨347, true, (25307/125000)⟩, ⟨378, true, (19233/200000)⟩, ⟨468, true, (78953/500000)⟩, ⟨158, true, (15639/40000)⟩, ⟨289, true, (372891/1000000)⟩, ⟨128, true, (169219/500000)⟩, ⟨259, true, (358427/1000000)⟩, ⟨245, true, (381043/1000000)⟩, ⟨18, true, (86993/250000)⟩, ⟨59, true, (6267/20000)⟩, ⟨49, true, (398133/1000000)⟩, ⟨39, true, (387743/1000000)⟩, ⟨34, true, (163549/500000)⟩, ⟨178, true, (176531/1000000)⟩, ⟨257, true, (4879/40000)⟩, ⟨56, true, (155519/1000000)⟩, ⟨578, true, (30361/250000)⟩, ⟨346, true, (70549/500000)⟩, ⟨369, true, (129263/1000000)⟩, ⟨456, true, (195043/1000000)⟩, ⟨126, true, (136683/1000000)⟩, ⟨168, true, (21751/200000)⟩, ⟨356, true, (155467/1000000)⟩, ⟨279, true, (35863/250000)⟩, ⟨129, true, (115461/1000000)⟩, ⟨146, true, (204539/1000000)⟩, ⟨248, true, (65019/500000)⟩, ⟨389, true, (26959/250000)⟩, ⟨138, true, (22851/200000)⟩, ⟨29, true, (55157/500000)⟩, ⟨156, true, (63861/200000)⟩, ⟨278, true, (323537/1000000)⟩, ⟨258, true, (356837/1000000)⟩, ⟨15, true, (330109/1000000)⟩, ⟨13, true, (332217/1000000)⟩, ⟨249, true, (703617/1000000)⟩, ⟨189, true, (87071/500000)⟩, ⟨25, true, (8789/50000)⟩, ⟨247, false, (626791/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 36, 37, 38, 40, 41, 42, 45, 47, 51, 53, 60, 62, 63, 64, 65, 68, 79, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [58, 28, 87, 2, 35, 17, 15], ⟨69, true, (178217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [58, 81, 27, 3, 6, 7, 75], ⟨467, true, (153083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [59, 82, 28, 4, 40, 83, 11], ⟨568, true, (186503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 83, 29, 5, 40, 10, 22], ⟨678, true, (28679/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 84, 30, 6, 33, 83, 72], ⟨679, true, (100109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 85, 31, 7, 15, 38, 47], ⟨689, true, (78859/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [62, 31, 93, 94, 47, 18], ⟨269, true, (7217/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 38, 33, 95, 97, 90, 41], ⟨368, true, (19051/200000)⟩⟩]
def state20 : List Endpoint := [⟨368, true, (19051/200000)⟩, ⟨269, true, (7217/50000)⟩, ⟨689, true, (78859/500000)⟩, ⟨679, true, (100109/1000000)⟩, ⟨678, true, (28679/200000)⟩, ⟨568, true, (186503/1000000)⟩, ⟨467, true, (153083/1000000)⟩, ⟨69, true, (178217/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [52, 6, 12, 96, 38, 81, 76], ⟨169, true, (128193/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [59, 80, 83, 86, 109, 52, 108], ⟨27, true, (4409/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 81, 84, 87, 28, 107, 50], ⟨37, true, (365731/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [60, 79, 83, 85, 94, 45, 44], ⟨378, true, (24937/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [60, 79, 84, 15, 44, 66], ⟨247, false, (624571/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [61, 80, 85, 16, 102, 24, 43], ⟨127, true, (197371/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [62, 81, 86, 17, 55, 24], ⟨279, true, (72011/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [61, 82, 84, 37, 54, 29, 107], ⟨17, true, (159617/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (159617/1000000)⟩, ⟨279, true, (72011/500000)⟩, ⟨127, true, (197371/1000000)⟩, ⟨247, false, (624571/1000000)⟩, ⟨378, true, (24937/250000)⟩, ⟨37, true, (365731/1000000)⟩, ⟨27, true, (4409/31250)⟩, ⟨169, true, (128193/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [62, 83, 85, 38, 52, 43, 7], ⟨167, true, (28139/200000)⟩⟩, ⟨.polynomial 63, [21, 12], ⟨249, true, (70707/100000)⟩⟩, ⟨.polynomial 64, [114, 19, 98], ⟨13, true, (347829/1000000)⟩⟩, ⟨.polynomial 65, [113, 110, 27], ⟨48, true, (171953/500000)⟩⟩, ⟨.polynomial 66, [113, 4, 91], ⟨15, true, (345617/1000000)⟩⟩, ⟨.polynomial 67, [42, 112, 18], ⟨58, true, (217511/500000)⟩⟩, ⟨.polynomial 68, [22, 113, 18], ⟨78, true, (92273/250000)⟩⟩, ⟨.polynomial 88, [114, 22, 17], ⟨89, true, (85787/200000)⟩⟩]
def state22 : List Endpoint := [⟨89, true, (85787/200000)⟩, ⟨78, true, (92273/250000)⟩, ⟨58, true, (217511/500000)⟩, ⟨15, true, (345617/1000000)⟩, ⟨48, true, (171953/500000)⟩, ⟨13, true, (347829/1000000)⟩, ⟨249, true, (70707/100000)⟩, ⟨167, true, (28139/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨89, true, (85787/200000)⟩, ⟨78, true, (92273/250000)⟩, ⟨58, true, (217511/500000)⟩, ⟨15, true, (345617/1000000)⟩, ⟨48, true, (171953/500000)⟩, ⟨13, true, (347829/1000000)⟩, ⟨249, true, (70707/100000)⟩, ⟨167, true, (28139/200000)⟩, ⟨17, true, (159617/1000000)⟩, ⟨279, true, (72011/500000)⟩, ⟨127, true, (197371/1000000)⟩, ⟨247, false, (624571/1000000)⟩, ⟨378, true, (24937/250000)⟩, ⟨37, true, (365731/1000000)⟩, ⟨27, true, (4409/31250)⟩, ⟨368, true, (19051/200000)⟩, ⟨269, true, (7217/50000)⟩, ⟨689, true, (78859/500000)⟩, ⟨679, true, (100109/1000000)⟩, ⟨678, true, (28679/200000)⟩, ⟨568, true, (186503/1000000)⟩, ⟨69, true, (178217/1000000)⟩, ⟨16, true, (161829/1000000)⟩, ⟨236, true, (31189/250000)⟩, ⟨478, true, (161221/1000000)⟩, ⟨267, true, (100111/1000000)⟩, ⟨347, true, (25307/125000)⟩, ⟨245, true, (381043/1000000)⟩, ⟨49, true, (398133/1000000)⟩, ⟨257, true, (4879/40000)⟩, ⟨346, true, (70549/500000)⟩, ⟨369, true, (129263/1000000)⟩, ⟨126, true, (136683/1000000)⟩, ⟨129, true, (115461/1000000)⟩, ⟨248, true, (65019/500000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 30, 37, 40, 44, 47, 48, 50, 54, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [23, 32, 70], ⟨123, true, (354439/1000000)⟩⟩, ⟨.polynomial 70, [24, 17, 32], ⟨239, true, (398359/1000000)⟩⟩, ⟨.polynomial 71, [31, 12, 63], ⟨125, true, (206173/500000)⟩⟩, ⟨.polynomial 72, [80, 79, 23], ⟨258, true, (372503/1000000)⟩⟩, ⟨.polynomial 73, [33, 13, 63], ⟨259, true, (358997/1000000)⟩⟩, ⟨.polynomial 74, [30, 81, 24], ⟨278, true, (168253/500000)⟩⟩, ⟨.polynomial 75, [82, 22, 23], ⟨289, true, (197529/500000)⟩⟩, ⟨.polynomial 1, [33, 76, 69], ⟨349, true, (48557/125000)⟩⟩]
def state23 : List Endpoint := [⟨349, true, (48557/125000)⟩, ⟨289, true, (197529/500000)⟩, ⟨278, true, (168253/500000)⟩, ⟨259, true, (358997/1000000)⟩, ⟨258, true, (372503/1000000)⟩, ⟨125, true, (206173/500000)⟩, ⟨239, true, (398359/1000000)⟩, ⟨123, true, (354439/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 76, [32, 70, 65], ⟨489, true, (347221/1000000)⟩⟩, ⟨.polynomial 77, [70, 44, 16], ⟨156, true, (333189/1000000)⟩⟩, ⟨.polynomial 78, [45, 69, 28], ⟨569, true, (292603/1000000)⟩⟩, ⟨.polynomial 2, [101, 44, 100, 17, 56], ⟨29, true, (3493/31250)⟩⟩, ⟨.polynomial 79, [92, 18, 10, 46, 55], ⟨234, true, (33531/250000)⟩⟩, ⟨.polynomial 3, [91, 8, 19, 90, 59], ⟨269, true, (144887/1000000)⟩⟩, ⟨.polynomial 5, [13, 87, 94, 88, 63], ⟨138, true, (11761/100000)⟩⟩, ⟨.polynomial 80, [95, 7, 13, 88, 64], ⟨389, true, (110871/1000000)⟩⟩]
def state24 : List Endpoint := [⟨389, true, (110871/1000000)⟩, ⟨138, true, (11761/100000)⟩, ⟨269, true, (144887/1000000)⟩, ⟨234, true, (33531/250000)⟩, ⟨29, true, (3493/31250)⟩, ⟨569, true, (292603/1000000)⟩, ⟨156, true, (333189/1000000)⟩, ⟨489, true, (347221/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 6, [3, 7, 22, 89, 58], ⟨248, true, (34063/250000)⟩⟩, ⟨.polynomial 14, [91, 7, 87, 85, 58], ⟨146, true, (106073/500000)⟩⟩, ⟨.polynomial 15, [6, 81, 100, 24, 71], ⟨129, true, (7271/62500)⟩⟩, ⟨.polynomial 89, [101, 10, 19, 82, 72], ⟨189, true, (45591/250000)⟩⟩, ⟨.polynomial 16, [26, 77, 13, 82, 58], ⟨279, true, (147449/1000000)⟩⟩, ⟨.polynomial 19, [96, 29, 89, 34, 95, 104, 62], ⟨47, true, (9493/50000)⟩⟩, ⟨.polynomial 82, [94, 103, 12, 107, 92, 24, 72], ⟨356, true, (32107/200000)⟩⟩, ⟨.polynomial 83, [93, 19, 38, 20, 8, 100, 71], ⟨168, true, (22539/200000)⟩⟩]
def state25 : List Endpoint := [⟨168, true, (22539/200000)⟩, ⟨356, true, (32107/200000)⟩, ⟨47, true, (9493/50000)⟩, ⟨279, true, (147449/1000000)⟩, ⟨189, true, (45591/250000)⟩, ⟨129, true, (7271/62500)⟩, ⟨146, true, (106073/500000)⟩, ⟨248, true, (34063/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [96, 112, 27, 47, 29, 101, 80], ⟨126, true, (17813/125000)⟩⟩, ⟨.polynomial 28, [52, 95, 102, 99, 103, 97, 72], ⟨456, true, (98133/500000)⟩⟩, ⟨.polynomial 29, [89, 49, 7, 56, 32, 96, 71], ⟨369, true, (66731/500000)⟩⟩, ⟨.polynomial 30, [10, 0, 18, 50, 33, 42, 70], ⟨346, true, (147011/1000000)⟩⟩, ⟨.polynomial 85, [111, 19, 29, 93, 30, 90, 81], ⟨578, true, (128493/1000000)⟩⟩, ⟨.polynomial 32, [119, 18, 57, 106, 17, 3, 73], ⟨56, true, (40103/250000)⟩⟩, ⟨.polynomial 33, [120, 89, 36, 113, 18, 97, 83], ⟨257, true, (30631/250000)⟩⟩, ⟨.polynomial 36, [110, 88, 94, 25, 12, 55, 75], ⟨178, true, (182067/1000000)⟩⟩]
def state26 : List Endpoint := [⟨178, true, (182067/1000000)⟩, ⟨257, true, (30631/250000)⟩, ⟨56, true, (40103/250000)⟩, ⟨578, true, (128493/1000000)⟩, ⟨346, true, (147011/1000000)⟩, ⟨369, true, (66731/500000)⟩, ⟨456, true, (98133/500000)⟩, ⟨126, true, (17813/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [119, 90, 35, 101, 37, 91, 73], ⟨79, true, (32663/250000)⟩⟩, ⟨.polynomial 86, [119, 117, 5], ⟨34, true, (333011/1000000)⟩⟩, ⟨.polynomial 87, [120, 55, 7], ⟨39, true, (404679/1000000)⟩⟩, ⟨.polynomial 41, [13, 2, 97], ⟨49, true, (51689/125000)⟩⟩, ⟨.polynomial 44, [119, 3, 95], ⟨59, true, (79163/250000)⟩⟩, ⟨.polynomial 45, [59, 118, 13], ⟨18, true, (91881/250000)⟩⟩, ⟨.polynomial 90, [61, 13, 108], ⟨123, true, (18013/50000)⟩⟩, ⟨.polynomial 48, [117, 116, 13], ⟨245, true, (191133/500000)⟩⟩]
def state27 : List Endpoint := [⟨245, true, (191133/500000)⟩, ⟨123, true, (18013/50000)⟩, ⟨18, true, (91881/250000)⟩, ⟨59, true, (79163/250000)⟩, ⟨49, true, (51689/125000)⟩, ⟨39, true, (404679/1000000)⟩, ⟨34, true, (333011/1000000)⟩, ⟨79, true, (32663/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [9, 19, 99], ⟨259, true, (362973/1000000)⟩⟩, ⟨.polynomial 53, [16, 117, 17], ⟨128, true, (348199/1000000)⟩⟩, ⟨.polynomial 54, [118, 28, 59], ⟨289, true, (79121/200000)⟩⟩, ⟨.polynomial 56, [104, 14, 11], ⟨158, true, (10089/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [99, 114, 66, 130, 45, 56, 12], ⟨678, true, (149301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [100, 115, 67, 131, 45, 29, 25], ⟨689, true, (165763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [100, 19, 67, 132, 50, 119, 37], ⟨468, true, (81021/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [99, 108, 55, 130, 13, 122, 121], ⟨347, true, (20329/100000)⟩⟩]
def state28 : List Endpoint := [⟨347, true, (20329/100000)⟩, ⟨468, true, (81021/500000)⟩, ⟨689, true, (165763/1000000)⟩, ⟨678, true, (149301/1000000)⟩, ⟨158, true, (10089/25000)⟩, ⟨289, true, (79121/200000)⟩, ⟨128, true, (348199/1000000)⟩, ⟨259, true, (362973/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨347, true, (20329/100000)⟩, ⟨468, true, (81021/500000)⟩, ⟨689, true, (165763/1000000)⟩, ⟨678, true, (149301/1000000)⟩, ⟨158, true, (10089/25000)⟩, ⟨289, true, (79121/200000)⟩, ⟨128, true, (348199/1000000)⟩, ⟨259, true, (362973/1000000)⟩, ⟨245, true, (191133/500000)⟩, ⟨123, true, (18013/50000)⟩, ⟨18, true, (91881/250000)⟩, ⟨59, true, (79163/250000)⟩, ⟨49, true, (51689/125000)⟩, ⟨39, true, (404679/1000000)⟩, ⟨34, true, (333011/1000000)⟩, ⟨79, true, (32663/250000)⟩, ⟨257, true, (30631/250000)⟩, ⟨56, true, (40103/250000)⟩, ⟨578, true, (128493/1000000)⟩, ⟨346, true, (147011/1000000)⟩, ⟨369, true, (66731/500000)⟩, ⟨456, true, (98133/500000)⟩, ⟨126, true, (17813/125000)⟩, ⟨168, true, (22539/200000)⟩, ⟨356, true, (32107/200000)⟩, ⟨279, true, (147449/1000000)⟩, ⟨129, true, (7271/62500)⟩, ⟨146, true, (106073/500000)⟩, ⟨248, true, (34063/250000)⟩, ⟨389, true, (110871/1000000)⟩, ⟨138, true, (11761/100000)⟩, ⟨269, true, (144887/1000000)⟩, ⟨29, true, (3493/31250)⟩, ⟨156, true, (333189/1000000)⟩, ⟨489, true, (347221/1000000)⟩, ⟨258, true, (372503/1000000)⟩, ⟨15, true, (345617/1000000)⟩, ⟨48, true, (171953/500000)⟩, ⟨13, true, (347829/1000000)⟩, ⟨249, true, (70707/100000)⟩, ⟨247, false, (624571/1000000)⟩, ⟨37, true, (365731/1000000)⟩, ⟨27, true, (4409/31250)⟩, ⟨16, true, (161829/1000000)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 36, 38, 39, 44, 51, 52, 53, 54, 59, 61, 62, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [60, 68, 15, 92, 99, 8, 39], ⟨247, true, (179881/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [61, 69, 16, 93, 98, 87, 32], ⟨267, true, (100311/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [62, 70, 17, 94, 39, 77, 36], ⟨478, true, (82089/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [62, 26, 93, 46, 103, 12, 92], ⟨236, true, (15751/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [61, 28, 90, 0, 102, 42, 40], ⟨16, true, (166747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [62, 29, 91, 1, 47, 46, 97], ⟨67, true, (17117/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [63, 30, 92, 2, 38, 19, 17], ⟨69, true, (45559/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [63, 86, 29, 3, 6, 7, 80], ⟨467, true, (154403/1000000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (154403/1000000)⟩, ⟨69, true, (45559/250000)⟩, ⟨67, true, (17117/125000)⟩, ⟨16, true, (166747/1000000)⟩, ⟨236, true, (15751/125000)⟩, ⟨478, true, (82089/500000)⟩, ⟨267, true, (100311/1000000)⟩, ⟨247, true, (179881/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [64, 87, 30, 4, 43, 88, 12], ⟨568, true, (95839/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 88, 31, 5, 34, 87, 76], ⟨679, true, (1573/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [65, 31, 96, 97, 49, 17], ⟨269, true, (145427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 38, 33, 98, 100, 93, 41], ⟨368, true, (95611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [52, 4, 10, 99, 38, 84, 79], ⟨169, true, (64321/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 83, 86, 89, 27, 109, 51], ⟨37, true, (372321/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [62, 81, 85, 87, 96, 44, 43], ⟨378, true, (50471/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [62, 81, 86, 12, 43, 68], ⟨247, false, (31187/50000)⟩⟩]
def state30 : List Endpoint := [⟨247, false, (31187/50000)⟩, ⟨378, true, (50471/500000)⟩, ⟨37, true, (372321/1000000)⟩, ⟨169, true, (64321/500000)⟩, ⟨368, true, (95611/1000000)⟩, ⟨269, true, (145427/1000000)⟩, ⟨679, true, (1573/15625)⟩, ⟨568, true, (95839/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [63, 82, 87, 13, 104, 22, 42], ⟨127, true, (99659/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [64, 83, 88, 14, 56, 22], ⟨279, true, (73761/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [63, 84, 86, 36, 54, 28, 109], ⟨17, true, (164363/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [64, 85, 87, 37, 52, 42, 6], ⟨167, true, (18191/125000)⟩⟩, ⟨.polynomial 63, [18, 10], ⟨249, true, (707833/1000000)⟩⟩, ⟨.polynomial 64, [116, 16, 100], ⟨13, true, (352747/1000000)⟩⟩, ⟨.polynomial 65, [115, 112, 23], ⟨48, true, (174021/500000)⟩⟩, ⟨.polynomial 66, [115, 4, 93], ⟨15, true, (350363/1000000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (350363/1000000)⟩, ⟨48, true, (174021/500000)⟩, ⟨13, true, (352747/1000000)⟩, ⟨249, true, (707833/1000000)⟩, ⟨167, true, (18191/125000)⟩, ⟨17, true, (164363/1000000)⟩, ⟨279, true, (73761/500000)⟩, ⟨127, true, (99659/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨15, true, (350363/1000000)⟩, ⟨48, true, (174021/500000)⟩, ⟨13, true, (352747/1000000)⟩, ⟨249, true, (707833/1000000)⟩, ⟨167, true, (18191/125000)⟩, ⟨17, true, (164363/1000000)⟩, ⟨279, true, (73761/500000)⟩, ⟨127, true, (99659/500000)⟩, ⟨247, false, (31187/50000)⟩, ⟨378, true, (50471/500000)⟩, ⟨37, true, (372321/1000000)⟩, ⟨368, true, (95611/1000000)⟩, ⟨269, true, (145427/1000000)⟩, ⟨679, true, (1573/15625)⟩, ⟨568, true, (95839/500000)⟩, ⟨69, true, (45559/250000)⟩, ⟨67, true, (17117/125000)⟩, ⟨16, true, (166747/1000000)⟩, ⟨236, true, (15751/125000)⟩, ⟨478, true, (82089/500000)⟩, ⟨267, true, (100311/1000000)⟩, ⟨347, true, (20329/100000)⟩, ⟨689, true, (165763/1000000)⟩, ⟨678, true, (149301/1000000)⟩, ⟨245, true, (191133/500000)⟩, ⟨49, true, (51689/125000)⟩, ⟨257, true, (30631/250000)⟩, ⟨56, true, (40103/250000)⟩, ⟨346, true, (147011/1000000)⟩, ⟨369, true, (66731/500000)⟩, ⟨126, true, (17813/125000)⟩, ⟨129, true, (7271/62500)⟩, ⟨248, true, (34063/250000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 32, 36, 40, 41, 43, 44, 46, 50, 52, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 67, [27, 80, 14], ⟨58, true, (44509/100000)⟩⟩, ⟨.polynomial 68, [17, 81, 24], ⟨78, true, (379237/1000000)⟩⟩, ⟨.polynomial 88, [82, 17, 24], ⟨89, true, (440999/1000000)⟩⟩, ⟨.polynomial 69, [21, 33, 72], ⟨123, true, (45189/125000)⟩⟩, ⟨.polynomial 70, [22, 16, 33], ⟨239, true, (404897/1000000)⟩⟩, ⟨.polynomial 71, [31, 12, 65], ⟨125, true, (207421/500000)⟩⟩, ⟨.polynomial 72, [82, 81, 20], ⟨258, true, (188839/500000)⟩⟩, ⟨.polynomial 73, [33, 13, 65], ⟨259, true, (181523/500000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (181523/500000)⟩, ⟨258, true, (188839/500000)⟩, ⟨125, true, (207421/500000)⟩, ⟨239, true, (404897/1000000)⟩, ⟨123, true, (45189/125000)⟩, ⟨89, true, (440999/1000000)⟩, ⟨78, true, (379237/1000000)⟩, ⟨58, true, (44509/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 74, [28, 83, 31], ⟨278, true, (85653/250000)⟩⟩, ⟨.polynomial 75, [84, 21, 31], ⟨289, true, (40419/100000)⟩⟩, ⟨.polynomial 1, [31, 78, 71], ⟨349, true, (38929/100000)⟩⟩, ⟨.polynomial 76, [30, 72, 67], ⟨489, true, (175089/500000)⟩⟩, ⟨.polynomial 77, [72, 46, 16], ⟨156, true, (169011/500000)⟩⟩, ⟨.polynomial 78, [47, 71, 26], ⟨569, true, (146583/500000)⟩⟩, ⟨.polynomial 2, [103, 45, 102, 17, 58], ⟨29, true, (22427/200000)⟩⟩, ⟨.polynomial 79, [94, 18, 10, 47, 57], ⟨234, true, (69023/500000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (69023/500000)⟩, ⟨29, true, (22427/200000)⟩, ⟨569, true, (146583/500000)⟩, ⟨156, true, (169011/500000)⟩, ⟨489, true, (175089/500000)⟩, ⟨349, true, (38929/100000)⟩, ⟨289, true, (40419/100000)⟩, ⟨278, true, (85653/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 3, [93, 8, 19, 92, 61], ⟨269, true, (145541/1000000)⟩⟩, ⟨.polynomial 5, [13, 89, 96, 90, 65], ⟨138, true, (59303/500000)⟩⟩, ⟨.polynomial 80, [97, 7, 13, 90, 66], ⟨389, true, (111909/1000000)⟩⟩, ⟨.polynomial 6, [3, 7, 22, 91, 60], ⟨248, true, (27697/200000)⟩⟩, ⟨.polynomial 14, [93, 7, 89, 87, 60], ⟨146, true, (107397/500000)⟩⟩, ⟨.polynomial 15, [6, 83, 102, 24, 73], ⟨129, true, (116541/1000000)⟩⟩, ⟨.polynomial 89, [103, 10, 19, 84, 74], ⟨189, true, (186733/1000000)⟩⟩, ⟨.polynomial 16, [26, 79, 13, 84, 60], ⟨279, true, (148773/1000000)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (148773/1000000)⟩, ⟨189, true, (186733/1000000)⟩, ⟨129, true, (116541/1000000)⟩, ⟨146, true, (107397/500000)⟩, ⟨248, true, (27697/200000)⟩, ⟨389, true, (111909/1000000)⟩, ⟨138, true, (59303/500000)⟩, ⟨269, true, (145541/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [98, 29, 91, 34, 97, 106, 64], ⟨47, true, (96313/500000)⟩⟩, ⟨.polynomial 82, [96, 105, 12, 109, 94, 24, 74], ⟨356, true, (20297/125000)⟩⟩, ⟨.polynomial 83, [95, 19, 37, 20, 8, 102, 73], ⟨168, true, (113969/1000000)⟩⟩, ⟨.polynomial 23, [98, 114, 27, 45, 29, 103, 82], ⟨126, true, (144201/1000000)⟩⟩, ⟨.polynomial 28, [52, 97, 104, 101, 105, 99, 74], ⟨456, true, (98219/500000)⟩⟩, ⟨.polynomial 29, [91, 47, 7, 57, 32, 98, 73], ⟨369, true, (134761/1000000)⟩⟩, ⟨.polynomial 30, [10, 0, 18, 48, 33, 41, 72], ⟨346, true, (148847/1000000)⟩⟩, ⟨.polynomial 85, [113, 19, 29, 95, 30, 92, 83], ⟨578, true, (131079/1000000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (131079/1000000)⟩, ⟨346, true, (148847/1000000)⟩, ⟨369, true, (134761/1000000)⟩, ⟨456, true, (98219/500000)⟩, ⟨126, true, (144201/1000000)⟩, ⟨168, true, (113969/1000000)⟩, ⟨356, true, (20297/125000)⟩, ⟨47, true, (96313/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 91, [30, 91, 88, 32, 29, 92, 68], ⟨79, true, (65873/500000)⟩⟩, ⟨.polynomial 32, [122, 19, 58, 109, 18, 4, 76], ⟨56, true, (6493/40000)⟩⟩, ⟨.polynomial 33, [123, 92, 37, 116, 19, 100, 86], ⟨257, true, (122649/1000000)⟩⟩, ⟨.polynomial 36, [113, 91, 97, 26, 13, 54, 78], ⟨178, true, (184441/1000000)⟩⟩, ⟨.polynomial 86, [121, 119, 5], ⟨34, true, (334847/1000000)⟩⟩, ⟨.polynomial 87, [122, 52, 7], ⟨39, true, (409997/1000000)⟩⟩, ⟨.polynomial 41, [13, 5, 99], ⟨49, true, (104343/250000)⟩⟩, ⟨.polynomial 44, [121, 6, 97], ⟨59, true, (158873/500000)⟩⟩]
def state36 : List Endpoint := [⟨59, true, (158873/500000)⟩, ⟨49, true, (104343/250000)⟩, ⟨39, true, (409997/1000000)⟩, ⟨34, true, (334847/1000000)⟩, ⟨178, true, (184441/1000000)⟩, ⟨257, true, (122649/1000000)⟩, ⟨56, true, (6493/40000)⟩, ⟨79, true, (65873/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨59, true, (158873/500000)⟩, ⟨49, true, (104343/250000)⟩, ⟨39, true, (409997/1000000)⟩, ⟨34, true, (334847/1000000)⟩, ⟨178, true, (184441/1000000)⟩, ⟨257, true, (122649/1000000)⟩, ⟨56, true, (6493/40000)⟩, ⟨79, true, (65873/500000)⟩, ⟨578, true, (131079/1000000)⟩, ⟨346, true, (148847/1000000)⟩, ⟨369, true, (134761/1000000)⟩, ⟨456, true, (98219/500000)⟩, ⟨126, true, (144201/1000000)⟩, ⟨168, true, (113969/1000000)⟩, ⟨356, true, (20297/125000)⟩, ⟨279, true, (148773/1000000)⟩, ⟨189, true, (186733/1000000)⟩, ⟨129, true, (116541/1000000)⟩, ⟨146, true, (107397/500000)⟩, ⟨248, true, (27697/200000)⟩, ⟨389, true, (111909/1000000)⟩, ⟨138, true, (59303/500000)⟩, ⟨269, true, (145541/1000000)⟩, ⟨29, true, (22427/200000)⟩, ⟨156, true, (169011/500000)⟩, ⟨489, true, (175089/500000)⟩, ⟨258, true, (188839/500000)⟩, ⟨89, true, (440999/1000000)⟩, ⟨78, true, (379237/1000000)⟩, ⟨15, true, (350363/1000000)⟩, ⟨48, true, (174021/500000)⟩, ⟨13, true, (352747/1000000)⟩, ⟨249, true, (707833/1000000)⟩, ⟨17, true, (164363/1000000)⟩, ⟨247, false, (31187/50000)⟩, ⟨378, true, (50471/500000)⟩, ⟨37, true, (372321/1000000)⟩, ⟨69, true, (45559/250000)⟩, ⟨16, true, (166747/1000000)⟩, ⟨236, true, (15751/125000)⟩, ⟨689, true, (165763/1000000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 33, 37, 38, 40, 41, 42, 43, 45, 48, 49, 50, 55, 57, 58, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [38, 88, 13], ⟨18, true, (93429/250000)⟩⟩, ⟨.polynomial 90, [40, 13, 78], ⟨123, true, (363209/1000000)⟩⟩, ⟨.polynomial 48, [87, 86, 13], ⟨245, true, (191219/500000)⟩⟩, ⟨.polynomial 52, [8, 18, 69], ⟨259, true, (182211/500000)⟩⟩, ⟨.polynomial 53, [16, 87, 17], ⟨128, true, (35117/100000)⟩⟩, ⟨.polynomial 54, [88, 27, 45], ⟨289, true, (25269/62500)⟩⟩, ⟨.polynomial 56, [74, 14, 10], ⟨158, true, (10213/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 84, 45, 100, 35, 42, 11], ⟨678, true, (75961/500000)⟩⟩]
def state37 : List Endpoint := [⟨678, true, (75961/500000)⟩, ⟨158, true, (10213/25000)⟩, ⟨289, true, (25269/62500)⟩, ⟨128, true, (35117/100000)⟩, ⟨259, true, (182211/500000)⟩, ⟨245, true, (191219/500000)⟩, ⟨123, true, (363209/1000000)⟩, ⟨18, true, (93429/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [70, 85, 46, 101, 35, 28, 24], ⟨689, true, (6753/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 19, 46, 102, 39, 89, 34], ⟨468, true, (81721/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 78, 43, 100, 13, 92, 91], ⟨347, true, (50887/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 77, 18, 101, 108, 8, 43], ⟨247, true, (14403/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [70, 78, 19, 102, 107, 96, 34], ⟨267, true, (100403/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [71, 79, 20, 103, 43, 86, 38], ⟨478, true, (165177/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [71, 27, 102, 52, 112, 12, 101], ⟨236, true, (31593/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [70, 29, 99, 0, 111, 46, 44], ⟨16, true, (168273/1000000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (168273/1000000)⟩, ⟨236, true, (31593/250000)⟩, ⟨478, true, (165177/1000000)⟩, ⟨267, true, (100403/1000000)⟩, ⟨247, true, (14403/40000)⟩, ⟨347, true, (50887/250000)⟩, ⟨468, true, (81721/500000)⟩, ⟨689, true, (6753/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [71, 30, 100, 1, 57, 52, 106], ⟨67, true, (34467/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [72, 31, 101, 2, 40, 19, 17], ⟨69, true, (18343/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [72, 95, 30, 3, 6, 7, 89], ⟨467, true, (154787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [73, 96, 31, 4, 45, 97, 12], ⟨568, true, (24191/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 97, 32, 5, 35, 96, 85], ⟨679, true, (100859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [74, 32, 105, 106, 53, 17], ⟨269, true, (2277/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 40, 34, 107, 109, 102, 43], ⟨368, true, (23929/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [57, 4, 10, 108, 40, 93, 88], ⟨169, true, (64391/500000)⟩⟩]
def state39 : List Endpoint := [⟨169, true, (64391/500000)⟩, ⟨368, true, (23929/250000)⟩, ⟨269, true, (2277/15625)⟩, ⟨679, true, (100859/1000000)⟩, ⟨568, true, (24191/125000)⟩, ⟨467, true, (154787/1000000)⟩, ⟨69, true, (18343/100000)⟩, ⟨67, true, (34467/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 92, 95, 98, 27, 118, 55], ⟨37, true, (18719/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [71, 90, 94, 96, 105, 46, 45], ⟨378, true, (101323/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [71, 90, 95, 12, 45, 77], ⟨247, false, (623441/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [72, 91, 96, 13, 113, 22, 44], ⟨127, true, (39973/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [73, 92, 97, 14, 60, 22], ⟨279, true, (37197/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [72, 93, 95, 37, 58, 28, 118], ⟨17, true, (41461/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [73, 94, 96, 38, 54, 43, 6], ⟨167, true, (147127/1000000)⟩⟩, ⟨.polynomial 63, [18, 10], ⟨249, true, (44257/62500)⟩⟩]
def state40 : List Endpoint := [⟨249, true, (44257/62500)⟩, ⟨167, true, (147127/1000000)⟩, ⟨17, true, (41461/250000)⟩, ⟨279, true, (37197/250000)⟩, ⟨127, true, (39973/200000)⟩, ⟨247, false, (623441/1000000)⟩, ⟨378, true, (101323/1000000)⟩, ⟨37, true, (18719/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨249, true, (44257/62500)⟩, ⟨167, true, (147127/1000000)⟩, ⟨17, true, (41461/250000)⟩, ⟨279, true, (37197/250000)⟩, ⟨127, true, (39973/200000)⟩, ⟨247, false, (623441/1000000)⟩, ⟨378, true, (101323/1000000)⟩, ⟨37, true, (18719/50000)⟩, ⟨368, true, (23929/250000)⟩, ⟨269, true, (2277/15625)⟩, ⟨679, true, (100859/1000000)⟩, ⟨568, true, (24191/125000)⟩, ⟨69, true, (18343/100000)⟩, ⟨67, true, (34467/250000)⟩, ⟨16, true, (168273/1000000)⟩, ⟨236, true, (31593/250000)⟩, ⟨478, true, (165177/1000000)⟩, ⟨267, true, (100403/1000000)⟩, ⟨347, true, (50887/250000)⟩, ⟨468, true, (81721/500000)⟩, ⟨689, true, (6753/40000)⟩, ⟨678, true, (75961/500000)⟩, ⟨245, true, (191219/500000)⟩, ⟨49, true, (104343/250000)⟩, ⟨257, true, (122649/1000000)⟩, ⟨56, true, (6493/40000)⟩, ⟨346, true, (148847/1000000)⟩, ⟨369, true, (134761/1000000)⟩, ⟨126, true, (144201/1000000)⟩, ⟨129, true, (116541/1000000)⟩, ⟨248, true, (27697/200000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 29, 33, 37, 38, 41, 42, 44, 49, 51, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 64, [83, 14, 67], ⟨13, true, (354273/1000000)⟩⟩, ⟨.polynomial 65, [82, 79, 20], ⟨48, true, (174721/500000)⟩⟩, ⟨.polynomial 66, [82, 4, 60], ⟨15, true, (87961/250000)⟩⟩, ⟨.polynomial 67, [28, 81, 14], ⟨58, true, (448853/1000000)⟩⟩, ⟨.polynomial 68, [17, 82, 25], ⟨78, true, (38279/100000)⟩⟩, ⟨.polynomial 88, [83, 17, 25], ⟨89, true, (89051/200000)⟩⟩, ⟨.polynomial 69, [21, 34, 73], ⟨123, true, (363573/1000000)⟩⟩, ⟨.polynomial 70, [22, 16, 34], ⟨239, true, (406861/1000000)⟩⟩]
def state41 : List Endpoint := [⟨239, true, (406861/1000000)⟩, ⟨123, true, (363573/1000000)⟩, ⟨89, true, (89051/200000)⟩, ⟨78, true, (38279/100000)⟩, ⟨58, true, (448853/1000000)⟩, ⟨15, true, (87961/250000)⟩, ⟨48, true, (174721/500000)⟩, ⟨13, true, (354273/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 71, [32, 12, 66], ⟨125, true, (207757/500000)⟩⟩, ⟨.polynomial 72, [83, 82, 20], ⟨258, true, (47441/125000)⟩⟩, ⟨.polynomial 73, [34, 13, 66], ⟨259, true, (364437/1000000)⟩⟩, ⟨.polynomial 74, [28, 84, 32], ⟨278, true, (13813/40000)⟩⟩, ⟨.polynomial 75, [85, 21, 32], ⟨289, true, (407553/1000000)⟩⟩, ⟨.polynomial 1, [31, 79, 72], ⟨349, true, (97387/250000)⟩⟩, ⟨.polynomial 76, [30, 73, 68], ⟨489, true, (351177/1000000)⟩⟩, ⟨.polynomial 77, [73, 47, 16], ⟨156, true, (339621/1000000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (339621/1000000)⟩, ⟨489, true, (351177/1000000)⟩, ⟨349, true, (97387/250000)⟩, ⟨289, true, (407553/1000000)⟩, ⟨278, true, (13813/40000)⟩, ⟨259, true, (364437/1000000)⟩, ⟨258, true, (47441/125000)⟩, ⟨125, true, (207757/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 78, [48, 72, 26], ⟨569, true, (293353/1000000)⟩⟩, ⟨.polynomial 2, [104, 46, 103, 17, 59], ⟨29, true, (11223/100000)⟩⟩, ⟨.polynomial 79, [95, 18, 10, 48, 58], ⟨234, true, (139417/1000000)⟩⟩, ⟨.polynomial 3, [94, 8, 19, 93, 62], ⟨269, true, (18221/125000)⟩⟩, ⟨.polynomial 5, [13, 90, 97, 91, 66], ⟨138, true, (118897/1000000)⟩⟩, ⟨.polynomial 80, [98, 7, 13, 91, 67], ⟨389, true, (112223/1000000)⟩⟩, ⟨.polynomial 6, [3, 7, 22, 92, 61], ⟨248, true, (34817/250000)⟩⟩, ⟨.polynomial 14, [94, 7, 90, 88, 61], ⟨146, true, (21567/100000)⟩⟩]
def state43 : List Endpoint := [⟨146, true, (21567/100000)⟩, ⟨248, true, (34817/250000)⟩, ⟨389, true, (112223/1000000)⟩, ⟨138, true, (118897/1000000)⟩, ⟨269, true, (18221/125000)⟩, ⟨234, true, (139417/1000000)⟩, ⟨29, true, (11223/100000)⟩, ⟨569, true, (293353/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 15, [6, 84, 103, 24, 74], ⟨129, true, (29151/250000)⟩⟩, ⟨.polynomial 89, [104, 10, 19, 85, 75], ⟨189, true, (18827/100000)⟩⟩, ⟨.polynomial 16, [26, 80, 13, 85, 61], ⟨279, true, (7463/50000)⟩⟩, ⟨.polynomial 19, [99, 29, 92, 34, 98, 107, 65], ⟨47, true, (19349/100000)⟩⟩, ⟨.polynomial 82, [97, 106, 12, 110, 95, 24, 75], ⟨356, true, (81519/500000)⟩⟩, ⟨.polynomial 83, [96, 19, 37, 20, 8, 103, 74], ⟨168, true, (114377/1000000)⟩⟩, ⟨.polynomial 23, [99, 115, 27, 45, 29, 104, 83], ⟨126, true, (72361/500000)⟩⟩, ⟨.polynomial 28, [53, 98, 105, 102, 106, 100, 75], ⟨456, true, (196463/1000000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (196463/1000000)⟩, ⟨126, true, (72361/500000)⟩, ⟨168, true, (114377/1000000)⟩, ⟨356, true, (81519/500000)⟩, ⟨47, true, (19349/100000)⟩, ⟨279, true, (7463/50000)⟩, ⟨189, true, (18827/100000)⟩, ⟨129, true, (29151/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 29, [92, 47, 7, 58, 32, 99, 74], ⟨369, true, (135161/1000000)⟩⟩, ⟨.polynomial 30, [10, 0, 18, 48, 33, 41, 73], ⟨346, true, (37359/250000)⟩⟩, ⟨.polynomial 85, [114, 19, 29, 96, 30, 93, 84], ⟨578, true, (132007/1000000)⟩⟩, ⟨.polynomial 91, [30, 92, 89, 32, 29, 93, 69], ⟨79, true, (132791/1000000)⟩⟩, ⟨.polynomial 32, [123, 19, 59, 110, 18, 4, 77], ⟨56, true, (162819/1000000)⟩⟩, ⟨.polynomial 33, [124, 93, 37, 117, 19, 101, 87], ⟨257, true, (122691/1000000)⟩⟩, ⟨.polynomial 36, [114, 92, 98, 26, 13, 54, 79], ⟨178, true, (3709/20000)⟩⟩, ⟨.polynomial 86, [122, 120, 5], ⟨34, true, (83859/250000)⟩⟩]
def state45 : List Endpoint := [⟨34, true, (83859/250000)⟩, ⟨178, true, (3709/20000)⟩, ⟨257, true, (122691/1000000)⟩, ⟨56, true, (162819/1000000)⟩, ⟨79, true, (132791/1000000)⟩, ⟨578, true, (132007/1000000)⟩, ⟨346, true, (37359/250000)⟩, ⟨369, true, (135161/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨34, true, (83859/250000)⟩, ⟨178, true, (3709/20000)⟩, ⟨257, true, (122691/1000000)⟩, ⟨56, true, (162819/1000000)⟩, ⟨79, true, (132791/1000000)⟩, ⟨578, true, (132007/1000000)⟩, ⟨346, true, (37359/250000)⟩, ⟨369, true, (135161/1000000)⟩, ⟨456, true, (196463/1000000)⟩, ⟨126, true, (72361/500000)⟩, ⟨168, true, (114377/1000000)⟩, ⟨356, true, (81519/500000)⟩, ⟨47, true, (19349/100000)⟩, ⟨279, true, (7463/50000)⟩, ⟨189, true, (18827/100000)⟩, ⟨129, true, (29151/250000)⟩, ⟨146, true, (21567/100000)⟩, ⟨248, true, (34817/250000)⟩, ⟨389, true, (112223/1000000)⟩, ⟨138, true, (118897/1000000)⟩, ⟨269, true, (18221/125000)⟩, ⟨29, true, (11223/100000)⟩, ⟨156, true, (339621/1000000)⟩, ⟨489, true, (351177/1000000)⟩, ⟨258, true, (47441/125000)⟩, ⟨89, true, (89051/200000)⟩, ⟨78, true, (38279/100000)⟩, ⟨15, true, (87961/250000)⟩, ⟨48, true, (174721/500000)⟩, ⟨13, true, (354273/1000000)⟩, ⟨249, true, (44257/62500)⟩, ⟨17, true, (41461/250000)⟩, ⟨247, false, (623441/1000000)⟩, ⟨378, true, (101323/1000000)⟩, ⟨37, true, (18719/50000)⟩, ⟨69, true, (18343/100000)⟩, ⟨16, true, (168273/1000000)⟩, ⟨236, true, (31593/250000)⟩, ⟨689, true, (6753/40000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 30, 34, 35, 37, 38, 39, 40, 42, 45, 46, 47, 52, 54, 55, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 87, [91, 35, 7], ⟨39, true, (411591/1000000)⟩⟩, ⟨.polynomial 41, [13, 5, 68], ⟨49, true, (419281/1000000)⟩⟩, ⟨.polynomial 44, [90, 6, 66], ⟨59, true, (318791/1000000)⟩⟩, ⟨.polynomial 45, [39, 89, 13], ⟨18, true, (7513/20000)⟩⟩, ⟨.polynomial 90, [41, 13, 79], ⟨123, true, (182047/500000)⟩⟩, ⟨.polynomial 48, [88, 87, 13], ⟨245, true, (382463/1000000)⟩⟩, ⟨.polynomial 52, [8, 19, 70], ⟨259, true, (364951/1000000)⟩⟩, ⟨.polynomial 53, [16, 88, 17], ⟨128, true, (352099/1000000)⟩⟩]
def state46 : List Endpoint := [⟨128, true, (352099/1000000)⟩, ⟨259, true, (364951/1000000)⟩, ⟨245, true, (382463/1000000)⟩, ⟨123, true, (182047/500000)⟩, ⟨18, true, (7513/20000)⟩, ⟨59, true, (318791/1000000)⟩, ⟨49, true, (419281/1000000)⟩, ⟨39, true, (411591/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 54, [89, 28, 46], ⟨289, true, (407593/1000000)⟩⟩, ⟨.polynomial 56, [75, 14, 10], ⟨158, true, (410457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 85, 46, 101, 36, 43, 11], ⟨678, true, (152839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [71, 86, 47, 102, 36, 29, 25], ⟨689, true, (84933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 19, 47, 103, 40, 90, 35], ⟨468, true, (81953/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 79, 44, 101, 13, 93, 92], ⟨347, true, (203631/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 78, 18, 102, 109, 8, 44], ⟨247, true, (360283/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [71, 79, 19, 103, 108, 97, 35], ⟨267, true, (20087/200000)⟩⟩]
def state47 : List Endpoint := [⟨267, true, (20087/200000)⟩, ⟨247, true, (360283/1000000)⟩, ⟨347, true, (203631/1000000)⟩, ⟨468, true, (81953/500000)⟩, ⟨689, true, (84933/500000)⟩, ⟨678, true, (152839/1000000)⟩, ⟨158, true, (410457/1000000)⟩, ⟨289, true, (407593/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [72, 80, 20, 104, 44, 87, 39], ⟨478, true, (33103/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 27, 103, 53, 113, 12, 102], ⟨236, true, (63241/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [71, 29, 100, 0, 112, 47, 45], ⟨16, true, (42187/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [72, 30, 101, 1, 58, 53, 107], ⟨67, true, (34541/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [73, 31, 102, 2, 41, 19, 17], ⟨69, true, (1839/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [73, 96, 30, 3, 6, 7, 90], ⟨467, true, (77461/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [74, 97, 31, 4, 46, 98, 12], ⟨568, true, (194213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 98, 32, 5, 36, 97, 86], ⟨679, true, (100927/1000000)⟩⟩]
def state48 : List Endpoint := [⟨679, true, (100927/1000000)⟩, ⟨568, true, (194213/1000000)⟩, ⟨467, true, (77461/500000)⟩, ⟨69, true, (1839/10000)⟩, ⟨67, true, (34541/250000)⟩, ⟨16, true, (42187/250000)⟩, ⟨236, true, (63241/500000)⟩, ⟨478, true, (33103/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 32, 106, 107, 54, 17], ⟨269, true, (72919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 41, 34, 108, 110, 103, 44], ⟨368, true, (95747/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [58, 4, 10, 109, 41, 94, 89], ⟨169, true, (128829/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [72, 93, 96, 99, 27, 119, 56], ⟨37, true, (375031/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [72, 91, 95, 97, 106, 47, 46], ⟨378, true, (25359/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [72, 91, 96, 12, 46, 78], ⟨247, false, (623337/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [73, 92, 97, 13, 114, 22, 45], ⟨127, true, (50009/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [74, 93, 98, 14, 61, 22], ⟨279, true, (74633/500000)⟩⟩]
def state49 : List Endpoint := [⟨279, true, (74633/500000)⟩, ⟨127, true, (50009/250000)⟩, ⟨247, false, (623337/1000000)⟩, ⟨378, true, (25359/250000)⟩, ⟨37, true, (375031/1000000)⟩, ⟨169, true, (128829/1000000)⟩, ⟨368, true, (95747/1000000)⟩, ⟨269, true, (72919/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨279, true, (74633/500000)⟩, ⟨127, true, (50009/250000)⟩, ⟨247, false, (623337/1000000)⟩, ⟨378, true, (25359/250000)⟩, ⟨37, true, (375031/1000000)⟩, ⟨169, true, (128829/1000000)⟩, ⟨368, true, (95747/1000000)⟩, ⟨269, true, (72919/500000)⟩, ⟨679, true, (100927/1000000)⟩, ⟨568, true, (194213/1000000)⟩, ⟨69, true, (1839/10000)⟩, ⟨67, true, (34541/250000)⟩, ⟨16, true, (42187/250000)⟩, ⟨236, true, (63241/500000)⟩, ⟨478, true, (33103/200000)⟩, ⟨267, true, (20087/200000)⟩, ⟨347, true, (203631/1000000)⟩, ⟨468, true, (81953/500000)⟩, ⟨689, true, (84933/500000)⟩, ⟨678, true, (152839/1000000)⟩, ⟨245, true, (382463/1000000)⟩, ⟨18, true, (7513/20000)⟩, ⟨49, true, (419281/1000000)⟩, ⟨257, true, (122691/1000000)⟩, ⟨56, true, (162819/1000000)⟩, ⟨578, true, (132007/1000000)⟩, ⟨346, true, (37359/250000)⟩, ⟨369, true, (135161/1000000)⟩, ⟨126, true, (72361/500000)⟩, ⟨168, true, (114377/1000000)⟩, ⟨129, true, (29151/250000)⟩, ⟨248, true, (34817/250000)⟩, ⟨156, true, (339621/1000000)⟩, ⟨15, true, (87961/250000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 26, 28, 30, 34, 35, 37, 38, 39, 41, 42, 47, 49, 54, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [36, 57, 59, 25, 33, 21, 82], ⟨17, true, (83153/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [37, 58, 60, 26, 33, 30, 6], ⟨167, true, (147647/1000000)⟩⟩, ⟨.polynomial 63, [17, 10], ⟨249, true, (177053/250000)⟩⟩, ⟨.polynomial 64, [89, 15, 73], ⟨13, true, (88687/250000)⟩⟩, ⟨.polynomial 65, [88, 85, 21], ⟨48, true, (174953/500000)⟩⟩, ⟨.polynomial 66, [88, 4, 66], ⟨15, true, (176153/500000)⟩⟩, ⟨.polynomial 67, [30, 87, 15], ⟨58, true, (28127/62500)⟩⟩, ⟨.polynomial 68, [18, 88, 26], ⟨78, true, (384003/1000000)⟩⟩]
def state50 : List Endpoint := [⟨78, true, (384003/1000000)⟩, ⟨58, true, (28127/62500)⟩, ⟨15, true, (176153/500000)⟩, ⟨48, true, (174953/500000)⟩, ⟨13, true, (88687/250000)⟩, ⟨249, true, (177053/250000)⟩, ⟨167, true, (147647/1000000)⟩, ⟨17, true, (83153/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 88, [89, 18, 26], ⟨89, true, (223383/500000)⟩⟩, ⟨.polynomial 69, [22, 37, 79], ⟨123, true, (91051/250000)⟩⟩, ⟨.polynomial 70, [23, 17, 37], ⟨239, true, (407481/1000000)⟩⟩, ⟨.polynomial 71, [34, 12, 72], ⟨125, true, (415727/1000000)⟩⟩, ⟨.polynomial 72, [89, 88, 21], ⟨258, true, (380213/1000000)⟩⟩, ⟨.polynomial 73, [36, 13, 72], ⟨259, true, (364957/1000000)⟩⟩, ⟨.polynomial 74, [29, 90, 33], ⟨278, true, (173137/500000)⟩⟩, ⟨.polynomial 75, [91, 22, 33], ⟨289, true, (6386/15625)⟩⟩]
def state51 : List Endpoint := [⟨289, true, (6386/15625)⟩, ⟨278, true, (173137/500000)⟩, ⟨259, true, (364957/1000000)⟩, ⟨258, true, (380213/1000000)⟩, ⟨125, true, (415727/1000000)⟩, ⟨239, true, (407481/1000000)⟩, ⟨123, true, (91051/250000)⟩, ⟨89, true, (223383/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 1, [32, 85, 78], ⟨349, true, (389631/1000000)⟩⟩, ⟨.polynomial 76, [31, 79, 74], ⟨489, true, (70303/200000)⟩⟩, ⟨.polynomial 77, [79, 53, 16], ⟨156, true, (340141/1000000)⟩⟩, ⟨.polynomial 78, [54, 78, 27], ⟨569, true, (293421/1000000)⟩⟩, ⟨.polynomial 2, [110, 50, 109, 17, 65], ⟨29, true, (112261/1000000)⟩⟩, ⟨.polynomial 79, [101, 18, 10, 52, 64], ⟨234, true, (13989/100000)⟩⟩, ⟨.polynomial 3, [100, 8, 19, 99, 68], ⟨269, true, (36463/250000)⟩⟩, ⟨.polynomial 5, [13, 96, 103, 97, 72], ⟨138, true, (59493/500000)⟩⟩]
def state52 : List Endpoint := [⟨138, true, (59493/500000)⟩, ⟨269, true, (36463/250000)⟩, ⟨234, true, (13989/100000)⟩, ⟨29, true, (112261/1000000)⟩, ⟨569, true, (293421/1000000)⟩, ⟨156, true, (340141/1000000)⟩, ⟨489, true, (70303/200000)⟩, ⟨349, true, (389631/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 80, [104, 7, 13, 97, 73], ⟨389, true, (56161/500000)⟩⟩, ⟨.polynomial 6, [3, 7, 22, 98, 67], ⟨248, true, (69769/500000)⟩⟩, ⟨.polynomial 14, [100, 7, 96, 94, 67], ⟨146, true, (43191/200000)⟩⟩, ⟨.polynomial 15, [6, 90, 109, 24, 80], ⟨129, true, (933/8000)⟩⟩, ⟨.polynomial 89, [110, 10, 19, 91, 81], ⟨189, true, (188813/1000000)⟩⟩, ⟨.polynomial 16, [26, 86, 13, 91, 67], ⟨279, true, (37357/250000)⟩⟩, ⟨.polynomial 19, [105, 29, 98, 34, 104, 113, 71], ⟨47, true, (193763/1000000)⟩⟩, ⟨.polynomial 82, [103, 112, 12, 116, 101, 24, 81], ⟨356, true, (10203/62500)⟩⟩]
def state53 : List Endpoint := [⟨356, true, (10203/62500)⟩, ⟨47, true, (193763/1000000)⟩, ⟨279, true, (37357/250000)⟩, ⟨189, true, (188813/1000000)⟩, ⟨129, true, (933/8000)⟩, ⟨146, true, (43191/200000)⟩, ⟨248, true, (69769/500000)⟩, ⟨389, true, (56161/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 83, [102, 19, 38, 20, 8, 109, 80], ⟨168, true, (114517/1000000)⟩⟩, ⟨.polynomial 23, [105, 121, 27, 46, 29, 110, 89], ⟨126, true, (36221/250000)⟩⟩, ⟨.polynomial 28, [54, 104, 111, 108, 112, 106, 81], ⟨456, true, (98233/500000)⟩⟩, ⟨.polynomial 29, [98, 48, 7, 61, 32, 105, 80], ⟨369, true, (135289/1000000)⟩⟩, ⟨.polynomial 30, [10, 0, 18, 49, 33, 42, 79], ⟨346, true, (149627/1000000)⟩⟩, ⟨.polynomial 85, [120, 19, 29, 102, 30, 99, 90], ⟨578, true, (16539/125000)⟩⟩, ⟨.polynomial 91, [30, 98, 95, 32, 29, 99, 75], ⟨79, true, (2663/20000)⟩⟩, ⟨.polynomial 32, [129, 19, 61, 116, 18, 4, 83], ⟨56, true, (3261/20000)⟩⟩]
def state54 : List Endpoint := [⟨56, true, (3261/20000)⟩, ⟨79, true, (2663/20000)⟩, ⟨578, true, (16539/125000)⟩, ⟨346, true, (149627/1000000)⟩, ⟨369, true, (135289/1000000)⟩, ⟨456, true, (98233/500000)⟩, ⟨126, true, (36221/250000)⟩, ⟨168, true, (114517/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨56, true, (3261/20000)⟩, ⟨79, true, (2663/20000)⟩, ⟨578, true, (16539/125000)⟩, ⟨346, true, (149627/1000000)⟩, ⟨369, true, (135289/1000000)⟩, ⟨456, true, (98233/500000)⟩, ⟨126, true, (36221/250000)⟩, ⟨168, true, (114517/1000000)⟩, ⟨356, true, (10203/62500)⟩, ⟨47, true, (193763/1000000)⟩, ⟨279, true, (37357/250000)⟩, ⟨189, true, (188813/1000000)⟩, ⟨129, true, (933/8000)⟩, ⟨146, true, (43191/200000)⟩, ⟨248, true, (69769/500000)⟩, ⟨389, true, (56161/500000)⟩, ⟨138, true, (59493/500000)⟩, ⟨269, true, (36463/250000)⟩, ⟨29, true, (112261/1000000)⟩, ⟨156, true, (340141/1000000)⟩, ⟨489, true, (70303/200000)⟩, ⟨278, true, (173137/500000)⟩, ⟨258, true, (380213/1000000)⟩, ⟨89, true, (223383/500000)⟩, ⟨78, true, (384003/1000000)⟩, ⟨15, true, (176153/500000)⟩, ⟨48, true, (174953/500000)⟩, ⟨13, true, (88687/250000)⟩, ⟨249, true, (177053/250000)⟩, ⟨17, true, (83153/500000)⟩, ⟨247, false, (623337/1000000)⟩, ⟨378, true, (25359/250000)⟩, ⟨37, true, (375031/1000000)⟩, ⟨69, true, (1839/10000)⟩, ⟨16, true, (42187/250000)⟩, ⟨236, true, (63241/500000)⟩, ⟨478, true, (33103/200000)⟩, ⟨689, true, (84933/500000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 25, 27, 31, 32, 34, 35, 36, 37, 39, 42, 43, 44, 50, 52, 53, 54, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 33, [94, 63, 28, 87, 18, 71, 57], ⟨257, true, (24541/200000)⟩⟩, ⟨.polynomial 36, [84, 62, 68, 22, 13, 37, 49], ⟨178, true, (185801/1000000)⟩⟩, ⟨.polynomial 86, [92, 90, 5], ⟨34, true, (335627/1000000)⟩⟩, ⟨.polynomial 87, [93, 36, 7], ⟨39, true, (412189/1000000)⟩⟩, ⟨.polynomial 41, [13, 5, 70], ⟨49, true, (419913/1000000)⟩⟩, ⟨.polynomial 44, [92, 6, 68], ⟨59, true, (6383/20000)⟩⟩, ⟨.polynomial 45, [40, 91, 13], ⟨18, true, (75253/200000)⟩⟩, ⟨.polynomial 90, [42, 13, 81], ⟨123, true, (182183/500000)⟩⟩]
def state55 : List Endpoint := [⟨123, true, (182183/500000)⟩, ⟨18, true, (75253/200000)⟩, ⟨59, true, (6383/20000)⟩, ⟨49, true, (419913/1000000)⟩, ⟨39, true, (412189/1000000)⟩, ⟨34, true, (335627/1000000)⟩, ⟨178, true, (185801/1000000)⟩, ⟨257, true, (24541/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 48, [90, 89, 13], ⟨245, true, (191233/500000)⟩⟩, ⟨.polynomial 52, [8, 19, 72], ⟨259, true, (365133/1000000)⟩⟩, ⟨.polynomial 53, [16, 90, 17], ⟨128, true, (352401/1000000)⟩⟩, ⟨.polynomial 54, [91, 28, 48], ⟨289, true, (204359/500000)⟩⟩, ⟨.polynomial 56, [77, 14, 10], ⟨158, true, (411113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 87, 47, 103, 37, 44, 11], ⟨678, true, (7657/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 88, 48, 104, 37, 29, 25], ⟨689, true, (170227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [73, 19, 48, 105, 41, 92, 35], ⟨468, true, (164059/1000000)⟩⟩]
def state56 : List Endpoint := [⟨468, true, (164059/1000000)⟩, ⟨689, true, (170227/1000000)⟩, ⟨678, true, (7657/50000)⟩, ⟨158, true, (411113/1000000)⟩, ⟨289, true, (204359/500000)⟩, ⟨128, true, (352401/1000000)⟩, ⟨259, true, (365133/1000000)⟩, ⟨245, true, (191233/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 81, 45, 103, 13, 95, 94], ⟨347, true, (101829/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 80, 18, 104, 111, 8, 45], ⟨247, true, (180177/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [73, 81, 19, 105, 110, 99, 35], ⟨267, true, (100447/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [74, 82, 20, 106, 45, 89, 39], ⟨478, true, (41407/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 27, 105, 54, 115, 12, 104], ⟨236, true, (25303/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [73, 29, 102, 0, 114, 48, 46], ⟨16, true, (33779/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [74, 30, 103, 1, 60, 54, 109], ⟨67, true, (69129/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [75, 31, 104, 2, 41, 19, 17], ⟨69, true, (36813/200000)⟩⟩]
def state57 : List Endpoint := [⟨69, true, (36813/200000)⟩, ⟨67, true, (69129/500000)⟩, ⟨16, true, (33779/200000)⟩, ⟨236, true, (25303/200000)⟩, ⟨478, true, (41407/250000)⟩, ⟨267, true, (100447/1000000)⟩, ⟨247, true, (180177/500000)⟩, ⟨347, true, (101829/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [75, 98, 30, 3, 6, 7, 92], ⟨467, true, (30993/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [76, 99, 31, 4, 47, 100, 12], ⟨568, true, (194451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 100, 32, 5, 36, 99, 88], ⟨679, true, (100951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [77, 32, 108, 109, 55, 17], ⟨269, true, (36469/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 41, 34, 110, 112, 105, 44], ⟨368, true, (95757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [59, 4, 10, 111, 41, 96, 91], ⟨169, true, (64423/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [74, 95, 98, 101, 27, 121, 57], ⟨37, true, (375239/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [74, 93, 97, 99, 108, 47, 46], ⟨378, true, (101471/1000000)⟩⟩]
def state58 : List Endpoint := [⟨378, true, (101471/1000000)⟩, ⟨37, true, (375239/1000000)⟩, ⟨169, true, (64423/500000)⟩, ⟨368, true, (95757/1000000)⟩, ⟨269, true, (36469/250000)⟩, ⟨679, true, (100951/1000000)⟩, ⟨568, true, (194451/1000000)⟩, ⟨467, true, (30993/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨378, true, (101471/1000000)⟩, ⟨37, true, (375239/1000000)⟩, ⟨169, true, (64423/500000)⟩, ⟨368, true, (95757/1000000)⟩, ⟨269, true, (36469/250000)⟩, ⟨679, true, (100951/1000000)⟩, ⟨568, true, (194451/1000000)⟩, ⟨69, true, (36813/200000)⟩, ⟨67, true, (69129/500000)⟩, ⟨16, true, (33779/200000)⟩, ⟨236, true, (25303/200000)⟩, ⟨478, true, (41407/250000)⟩, ⟨267, true, (100447/1000000)⟩, ⟨347, true, (101829/500000)⟩, ⟨468, true, (164059/1000000)⟩, ⟨689, true, (170227/1000000)⟩, ⟨678, true, (7657/50000)⟩, ⟨289, true, (204359/500000)⟩, ⟨128, true, (352401/1000000)⟩, ⟨245, true, (191233/500000)⟩, ⟨18, true, (75253/200000)⟩, ⟨49, true, (419913/1000000)⟩, ⟨257, true, (24541/200000)⟩, ⟨56, true, (3261/20000)⟩, ⟨578, true, (16539/125000)⟩, ⟨346, true, (149627/1000000)⟩, ⟨369, true, (135289/1000000)⟩, ⟨456, true, (98233/500000)⟩, ⟨126, true, (36221/250000)⟩, ⟨168, true, (114517/1000000)⟩, ⟨129, true, (933/8000)⟩, ⟨248, true, (69769/500000)⟩, ⟨156, true, (340141/1000000)⟩, ⟨15, true, (176153/500000)⟩, ⟨249, true, (177053/250000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 25, 27, 31, 32, 34, 35, 36, 37, 38, 39, 44, 46, 51, 57, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [39, 58, 63, 11, 31, 45], ⟨247, false, (6233/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [40, 59, 64, 12, 81, 19, 31], ⟨127, true, (200091/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [41, 60, 65, 13, 36, 19], ⟨279, true, (149429/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [40, 61, 63, 27, 36, 23, 86], ⟨17, true, (41613/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [41, 62, 64, 28, 36, 33, 6], ⟨167, true, (147821/1000000)⟩⟩, ⟨.polynomial 63, [17, 10], ⟨249, true, (88531/125000)⟩⟩, ⟨.polynomial 64, [93, 15, 77], ⟨13, true, (70979/200000)⟩⟩, ⟨.polynomial 65, [92, 89, 21], ⟨48, true, (350059/1000000)⟩⟩]
def state59 : List Endpoint := [⟨48, true, (350059/1000000)⟩, ⟨13, true, (70979/200000)⟩, ⟨249, true, (88531/125000)⟩, ⟨167, true, (147821/1000000)⟩, ⟨17, true, (41613/250000)⟩, ⟨279, true, (149429/1000000)⟩, ⟨127, true, (200091/1000000)⟩, ⟨247, false, (6233/10000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [92, 4, 70], ⟨15, true, (88113/250000)⟩⟩, ⟨.polynomial 67, [32, 91, 15], ⟨58, true, (450501/1000000)⟩⟩, ⟨.polynomial 68, [18, 92, 26], ⟨78, true, (192199/500000)⟩⟩, ⟨.polynomial 88, [93, 18, 26], ⟨89, true, (111823/250000)⟩⟩, ⟨.polynomial 69, [22, 40, 83], ⟨123, true, (364399/1000000)⟩⟩, ⟨.polynomial 70, [23, 17, 39], ⟨239, true, (1274/3125)⟩⟩, ⟨.polynomial 71, [36, 12, 76], ⟨125, true, (103949/250000)⟩⟩, ⟨.polynomial 72, [93, 92, 21], ⟨258, true, (380451/1000000)⟩⟩]
def state60 : List Endpoint := [⟨258, true, (380451/1000000)⟩, ⟨125, true, (103949/250000)⟩, ⟨239, true, (1274/3125)⟩, ⟨123, true, (364399/1000000)⟩, ⟨89, true, (111823/250000)⟩, ⟨78, true, (192199/500000)⟩, ⟨58, true, (450501/1000000)⟩, ⟨15, true, (88113/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 73, [38, 13, 76], ⟨259, true, (182567/500000)⟩⟩, ⟨.polynomial 74, [29, 94, 33], ⟨278, true, (346587/1000000)⟩⟩, ⟨.polynomial 75, [95, 22, 33], ⟨289, true, (409103/1000000)⟩⟩, ⟨.polynomial 1, [32, 89, 82], ⟨349, true, (194829/500000)⟩⟩, ⟨.polynomial 76, [31, 83, 78], ⟨489, true, (87907/250000)⟩⟩, ⟨.polynomial 77, [83, 57, 16], ⟨156, true, (68063/200000)⟩⟩, ⟨.polynomial 78, [58, 82, 27], ⟨569, true, (58689/200000)⟩⟩, ⟨.polynomial 2, [114, 53, 113, 17, 69], ⟨29, true, (112271/1000000)⟩⟩]
def state61 : List Endpoint := [⟨29, true, (112271/1000000)⟩, ⟨569, true, (58689/200000)⟩, ⟨156, true, (68063/200000)⟩, ⟨489, true, (87907/250000)⟩, ⟨349, true, (194829/500000)⟩, ⟨289, true, (409103/1000000)⟩, ⟨278, true, (346587/1000000)⟩, ⟨259, true, (182567/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 79, [105, 18, 10, 55, 68], ⟨234, true, (140051/1000000)⟩⟩, ⟨.polynomial 3, [104, 8, 19, 103, 72], ⟨269, true, (145881/1000000)⟩⟩, ⟨.polynomial 5, [13, 100, 107, 101, 76], ⟨138, true, (119013/1000000)⟩⟩, ⟨.polynomial 80, [108, 7, 13, 101, 77], ⟨389, true, (112353/1000000)⟩⟩, ⟨.polynomial 6, [3, 7, 22, 102, 71], ⟨248, true, (13963/100000)⟩⟩, ⟨.polynomial 14, [104, 7, 100, 98, 71], ⟨146, true, (4321/20000)⟩⟩, ⟨.polynomial 15, [6, 94, 113, 24, 84], ⟨129, true, (116633/1000000)⟩⟩, ⟨.polynomial 89, [114, 10, 19, 95, 85], ⟨189, true, (94501/500000)⟩⟩]
def state62 : List Endpoint := [⟨189, true, (94501/500000)⟩, ⟨129, true, (116633/1000000)⟩, ⟨146, true, (4321/20000)⟩, ⟨248, true, (13963/100000)⟩, ⟨389, true, (112353/1000000)⟩, ⟨138, true, (119013/1000000)⟩, ⟨269, true, (145881/1000000)⟩, ⟨234, true, (140051/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨189, true, (94501/500000)⟩, ⟨129, true, (116633/1000000)⟩, ⟨146, true, (4321/20000)⟩, ⟨248, true, (13963/100000)⟩, ⟨389, true, (112353/1000000)⟩, ⟨138, true, (119013/1000000)⟩, ⟨269, true, (145881/1000000)⟩, ⟨29, true, (112271/1000000)⟩, ⟨569, true, (58689/200000)⟩, ⟨156, true, (68063/200000)⟩, ⟨489, true, (87907/250000)⟩, ⟨289, true, (409103/1000000)⟩, ⟨278, true, (346587/1000000)⟩, ⟨258, true, (380451/1000000)⟩, ⟨125, true, (103949/250000)⟩, ⟨89, true, (111823/250000)⟩, ⟨78, true, (192199/500000)⟩, ⟨58, true, (450501/1000000)⟩, ⟨15, true, (88113/250000)⟩, ⟨48, true, (350059/1000000)⟩, ⟨13, true, (70979/200000)⟩, ⟨249, true, (88531/125000)⟩, ⟨17, true, (41613/250000)⟩, ⟨247, false, (6233/10000)⟩, ⟨378, true, (101471/1000000)⟩, ⟨37, true, (375239/1000000)⟩, ⟨368, true, (95757/1000000)⟩, ⟨69, true, (36813/200000)⟩, ⟨16, true, (33779/200000)⟩, ⟨236, true, (25303/200000)⟩, ⟨478, true, (41407/250000)⟩, ⟨245, true, (191233/500000)⟩, ⟨49, true, (419913/1000000)⟩, ⟨346, true, (149627/1000000)⟩, ⟨456, true, (98233/500000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 20, 21, 22, 23, 24, 25, 26, 28, 31, 32, 33, 35, 39, 41, 42, 43, 51, 53, 57, 59, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 16, [21, 58, 11, 63, 39], ⟨279, true, (74743/500000)⟩⟩, ⟨.polynomial 82, [74, 83, 10, 87, 72, 18, 52], ⟨356, true, (163327/1000000)⟩⟩, ⟨.polynomial 83, [73, 15, 28, 16, 7, 80, 51], ⟨168, true, (28641/250000)⟩⟩, ⟨.polynomial 23, [76, 92, 21, 32, 23, 81, 60], ⟨126, true, (144933/1000000)⟩⟩, ⟨.polynomial 29, [68, 33, 5, 37, 25, 75, 50], ⟨369, true, (13533/100000)⟩⟩, ⟨.polynomial 30, [8, 0, 15, 34, 26, 31, 49], ⟨346, true, (149689/1000000)⟩⟩, ⟨.polynomial 85, [90, 16, 22, 72, 23, 69, 60], ⟨578, true, (132421/1000000)⟩⟩, ⟨.polynomial 91, [23, 68, 65, 25, 22, 69, 45], ⟨79, true, (13327/100000)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (13327/100000)⟩, ⟨578, true, (132421/1000000)⟩, ⟨346, true, (149689/1000000)⟩, ⟨369, true, (13533/100000)⟩, ⟨126, true, (144933/1000000)⟩, ⟨168, true, (28641/250000)⟩, ⟨356, true, (163327/1000000)⟩, ⟨279, true, (74743/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 32, [99, 16, 40, 86, 15, 42, 53], ⟨56, true, (163127/1000000)⟩⟩, ⟨.polynomial 33, [100, 69, 30, 93, 16, 77, 63], ⟨257, true, (122711/1000000)⟩⟩, ⟨.polynomial 36, [90, 68, 74, 22, 11, 40, 55], ⟨178, true, (185917/1000000)⟩⟩, ⟨.polynomial 86, [98, 96, 5], ⟨34, true, (335689/1000000)⟩⟩, ⟨.polynomial 87, [99, 39, 7], ⟨39, true, (82479/200000)⟩⟩, ⟨.polynomial 44, [97, 5, 73], ⟨59, true, (31927/100000)⟩⟩, ⟨.polynomial 45, [42, 96, 11], ⟨18, true, (376459/1000000)⟩⟩, ⟨.polynomial 90, [44, 11, 86], ⟨123, true, (11389/31250)⟩⟩]
def state64 : List Endpoint := [⟨123, true, (11389/31250)⟩, ⟨18, true, (376459/1000000)⟩, ⟨59, true, (31927/100000)⟩, ⟨39, true, (82479/200000)⟩, ⟨34, true, (335689/1000000)⟩, ⟨178, true, (185917/1000000)⟩, ⟨257, true, (122711/1000000)⟩, ⟨56, true, (163127/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 52, [6, 15, 76], ⟨259, true, (365197/1000000)⟩⟩, ⟨.polynomial 53, [13, 94, 14], ⟨128, true, (352497/1000000)⟩⟩, ⟨.polynomial 56, [80, 11, 7], ⟨158, true, (205669/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 90, 47, 106, 35, 43, 8], ⟨678, true, (76619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [76, 91, 48, 107, 35, 24, 20], ⟨689, true, (3407/20000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [76, 16, 48, 108, 40, 95, 31], ⟨468, true, (16411/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [75, 84, 44, 106, 10, 98, 97], ⟨347, true, (203667/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [75, 83, 15, 107, 114, 54, 44], ⟨247, true, (180189/500000)⟩⟩]
def state65 : List Endpoint := [⟨247, true, (180189/500000)⟩, ⟨347, true, (203667/1000000)⟩, ⟨468, true, (16411/100000)⟩, ⟨689, true, (3407/20000)⟩, ⟨678, true, (76619/500000)⟩, ⟨158, true, (205669/500000)⟩, ⟨128, true, (352497/1000000)⟩, ⟨259, true, (365197/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [76, 84, 16, 108, 113, 102, 30], ⟨267, true, (100451/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [77, 85, 17, 109, 44, 92, 35], ⟨478, true, (82833/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [77, 23, 108, 54, 118, 10, 107], ⟨236, true, (5061/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [76, 25, 105, 0, 117, 47, 45], ⟨16, true, (168941/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [77, 26, 106, 1, 63, 53, 112], ⟨67, true, (138289/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [78, 27, 107, 2, 36, 16, 15], ⟨69, true, (4603/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [78, 101, 26, 3, 6, 7, 95], ⟨467, true, (77489/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [79, 102, 27, 4, 44, 103, 12], ⟨568, true, (48633/250000)⟩⟩]
def state66 : List Endpoint := [⟨568, true, (48633/250000)⟩, ⟨467, true, (77489/500000)⟩, ⟨69, true, (4603/25000)⟩, ⟨67, true, (138289/1000000)⟩, ⟨16, true, (168941/1000000)⟩, ⟨236, true, (5061/40000)⟩, ⟨478, true, (82833/500000)⟩, ⟨267, true, (100451/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨568, true, (48633/250000)⟩, ⟨467, true, (77489/500000)⟩, ⟨69, true, (4603/25000)⟩, ⟨67, true, (138289/1000000)⟩, ⟨16, true, (168941/1000000)⟩, ⟨236, true, (5061/40000)⟩, ⟨478, true, (82833/500000)⟩, ⟨267, true, (100451/1000000)⟩, ⟨347, true, (203667/1000000)⟩, ⟨468, true, (16411/100000)⟩, ⟨689, true, (3407/20000)⟩, ⟨678, true, (76619/500000)⟩, ⟨128, true, (352497/1000000)⟩, ⟨259, true, (365197/1000000)⟩, ⟨18, true, (376459/1000000)⟩, ⟨34, true, (335689/1000000)⟩, ⟨257, true, (122711/1000000)⟩, ⟨56, true, (163127/1000000)⟩, ⟨578, true, (132421/1000000)⟩, ⟨346, true, (149689/1000000)⟩, ⟨369, true, (13533/100000)⟩, ⟨126, true, (144933/1000000)⟩, ⟨168, true, (28641/250000)⟩, ⟨279, true, (74743/500000)⟩, ⟨129, true, (116633/1000000)⟩, ⟨146, true, (4321/20000)⟩, ⟨248, true, (13963/100000)⟩, ⟨389, true, (112353/1000000)⟩, ⟨138, true, (119013/1000000)⟩, ⟨156, true, (68063/200000)⟩, ⟨15, true, (88113/250000)⟩, ⟨13, true, (70979/200000)⟩, ⟨249, true, (88531/125000)⟩, ⟨247, false, (6233/10000)⟩, ⟨456, true, (98233/500000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (6217327789/12500000000)⟩, ⟨145, false, (130469379/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 20, 22, 23, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 41, 50, 52, 53, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 71, 21, 5, 23, 70, 59], ⟨679, true, (100959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 35, 79, 80, 33, 14], ⟨269, true, (14589/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 27, 23, 81, 83, 76, 30], ⟨368, true, (1197/12500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [36, 4, 10, 82, 27, 67, 62], ⟨169, true, (128851/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [45, 66, 69, 72, 19, 92, 35], ⟨37, true, (75061/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [45, 64, 68, 70, 79, 33, 32], ⟨378, true, (50741/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [45, 64, 69, 12, 86, 18, 30], ⟨127, true, (20011/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [44, 65, 67, 25, 37, 21, 90], ⟨17, true, (83249/500000)⟩⟩]
def state67 : List Endpoint := [⟨17, true, (83249/500000)⟩, ⟨127, true, (20011/100000)⟩, ⟨378, true, (50741/500000)⟩, ⟨37, true, (75061/200000)⟩, ⟨169, true, (128851/1000000)⟩, ⟨368, true, (1197/12500)⟩, ⟨269, true, (14589/100000)⟩, ⟨679, true, (100959/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [45, 66, 68, 26, 37, 30, 4], ⟨167, true, (147879/1000000)⟩⟩, ⟨.polynomial 63, [16, 8], ⟨249, true, (35413/50000)⟩⟩, ⟨.polynomial 64, [97, 14, 81], ⟨13, true, (354941/1000000)⟩⟩, ⟨.polynomial 65, [96, 93, 20], ⟨48, true, (35011/100000)⟩⟩, ⟨.polynomial 66, [96, 4, 74], ⟨15, true, (176249/500000)⟩⟩, ⟨.polynomial 67, [30, 95, 13], ⟨58, true, (450659/1000000)⟩⟩, ⟨.polynomial 68, [17, 96, 25], ⟨78, true, (384527/1000000)⟩⟩, ⟨.polynomial 88, [97, 17, 25], ⟨89, true, (44747/100000)⟩⟩]
def state68 : List Endpoint := [⟨89, true, (44747/100000)⟩, ⟨78, true, (384527/1000000)⟩, ⟨58, true, (450659/1000000)⟩, ⟨15, true, (176249/500000)⟩, ⟨48, true, (35011/100000)⟩, ⟨13, true, (354941/1000000)⟩, ⟨249, true, (35413/50000)⟩, ⟨167, true, (147879/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 69, [21, 37, 87], ⟨123, true, (182229/500000)⟩⟩, ⟨.polynomial 70, [22, 15, 37], ⟨239, true, (81549/200000)⟩⟩, ⟨.polynomial 71, [34, 11, 80], ⟨125, true, (415821/1000000)⟩⟩, ⟨.polynomial 72, [97, 96, 19], ⟨258, true, (95133/250000)⟩⟩, ⟨.polynomial 74, [27, 97, 31], ⟨278, true, (346689/1000000)⟩⟩, ⟨.polynomial 75, [98, 19, 31], ⟨289, true, (10231/25000)⟩⟩, ⟨.polynomial 1, [30, 92, 85], ⟨349, true, (389667/1000000)⟩⟩, ⟨.polynomial 76, [29, 86, 81], ⟨489, true, (175833/500000)⟩⟩]
def state69 : List Endpoint := [⟨489, true, (175833/500000)⟩, ⟨349, true, (389667/1000000)⟩, ⟨289, true, (10231/25000)⟩, ⟨278, true, (346689/1000000)⟩, ⟨258, true, (95133/250000)⟩, ⟨125, true, (415821/1000000)⟩, ⟨239, true, (81549/200000)⟩, ⟨123, true, (182229/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨489, true, (175833/500000)⟩, ⟨349, true, (389667/1000000)⟩, ⟨289, true, (10231/25000)⟩, ⟨278, true, (346689/1000000)⟩, ⟨258, true, (95133/250000)⟩, ⟨125, true, (415821/1000000)⟩, ⟨239, true, (81549/200000)⟩, ⟨123, true, (182229/500000)⟩, ⟨89, true, (44747/100000)⟩, ⟨78, true, (384527/1000000)⟩, ⟨58, true, (450659/1000000)⟩, ⟨15, true, (176249/500000)⟩, ⟨48, true, (35011/100000)⟩, ⟨13, true, (354941/1000000)⟩, ⟨249, true, (35413/50000)⟩, ⟨167, true, (147879/1000000)⟩, ⟨17, true, (83249/500000)⟩, ⟨378, true, (50741/500000)⟩, ⟨37, true, (75061/200000)⟩, ⟨368, true, (1197/12500)⟩, ⟨69, true, (4603/25000)⟩, ⟨16, true, (168941/1000000)⟩, ⟨236, true, (5061/40000)⟩, ⟨478, true, (82833/500000)⟩, ⟨259, true, (365197/1000000)⟩, ⟨346, true, (149689/1000000)⟩, ⟨129, true, (116633/1000000)⟩, ⟨248, true, (13963/100000)⟩, ⟨456, true, (98233/500000)⟩, ⟨27, true, (4409/31250)⟩, ⟨567, true, (49747/500000)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 26, 28, 29, 30, 37, 43, 48, 50, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 77, [54, 30, 15], ⟨156, true, (340373/1000000)⟩⟩, ⟨.polynomial 2, [83, 27, 82, 15, 39], ⟨29, true, (4491/40000)⟩⟩, ⟨.polynomial 79, [75, 16, 8, 29, 38], ⟨234, true, (28021/200000)⟩⟩, ⟨.polynomial 3, [74, 27, 17, 73, 42], ⟨269, true, (145891/1000000)⟩⟩, ⟨.polynomial 5, [11, 70, 77, 71, 46], ⟨138, true, (59511/500000)⟩⟩, ⟨.polynomial 80, [78, 6, 11, 71, 47], ⟨389, true, (28091/250000)⟩⟩, ⟨.polynomial 6, [3, 6, 20, 72, 41], ⟨248, true, (139661/1000000)⟩⟩, ⟨.polynomial 14, [74, 6, 70, 68, 41], ⟨146, true, (108041/500000)⟩⟩]
def state70 : List Endpoint := [⟨146, true, (108041/500000)⟩, ⟨248, true, (139661/1000000)⟩, ⟨389, true, (28091/250000)⟩, ⟨138, true, (59511/500000)⟩, ⟨269, true, (145891/1000000)⟩, ⟨234, true, (28021/200000)⟩, ⟨29, true, (4491/40000)⟩, ⟨156, true, (340373/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 15, [6, 64, 83, 22, 54], ⟨129, true, (29159/250000)⟩⟩, ⟨.polynomial 89, [84, 9, 17, 65, 55], ⟨189, true, (94533/500000)⟩⟩, ⟨.polynomial 16, [24, 60, 12, 65, 43], ⟨279, true, (74753/500000)⟩⟩, ⟨.polynomial 82, [76, 85, 10, 89, 74, 21, 54], ⟨356, true, (81677/500000)⟩⟩, ⟨.polynomial 83, [75, 16, 31, 17, 7, 82, 53], ⟨168, true, (5729/50000)⟩⟩, ⟨.polynomial 23, [78, 93, 24, 35, 26, 83, 62], ⟨126, true, (144949/1000000)⟩⟩, ⟨.polynomial 29, [70, 36, 5, 39, 28, 77, 52], ⟨369, true, (135343/1000000)⟩⟩, ⟨.polynomial 30, [8, 0, 15, 37, 29, 34, 51], ⟨346, true, (149709/1000000)⟩⟩]
def state71 : List Endpoint := [⟨346, true, (149709/1000000)⟩, ⟨369, true, (135343/1000000)⟩, ⟨126, true, (144949/1000000)⟩, ⟨168, true, (5729/50000)⟩, ⟨356, true, (81677/500000)⟩, ⟨279, true, (74753/500000)⟩, ⟨189, true, (94533/500000)⟩, ⟨129, true, (29159/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 85, [92, 16, 25, 74, 26, 71, 62], ⟨578, true, (132457/1000000)⟩⟩, ⟨.polynomial 91, [26, 70, 67, 28, 25, 71, 49], ⟨79, true, (133309/1000000)⟩⟩, ⟨.polynomial 33, [100, 70, 32, 94, 16, 78, 64], ⟨257, true, (15339/125000)⟩⟩, ⟨.polynomial 36, [91, 69, 75, 22, 10, 42, 56], ⟨178, true, (37191/200000)⟩⟩, ⟨.polynomial 86, [99, 97, 4], ⟨34, true, (335709/1000000)⟩⟩, ⟨.polynomial 87, [100, 41, 6], ⟨39, true, (412463/1000000)⟩⟩, ⟨.polynomial 44, [98, 4, 74], ⟨59, true, (319309/1000000)⟩⟩, ⟨.polynomial 45, [44, 97, 10], ⟨18, true, (376521/1000000)⟩⟩]
def state72 : List Endpoint := [⟨18, true, (376521/1000000)⟩, ⟨59, true, (319309/1000000)⟩, ⟨39, true, (412463/1000000)⟩, ⟨34, true, (335709/1000000)⟩, ⟨178, true, (37191/200000)⟩, ⟨257, true, (15339/125000)⟩, ⟨79, true, (133309/1000000)⟩, ⟨578, true, (132457/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 90, [46, 10, 87], ⟨123, true, (182237/500000)⟩⟩, ⟨.polynomial 52, [6, 14, 77], ⟨259, true, (182609/500000)⟩⟩, ⟨.polynomial 53, [12, 95, 13], ⟨128, true, (352529/1000000)⟩⟩, ⟨.polynomial 56, [81, 10, 7], ⟨158, true, (102853/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 91, 49, 107, 37, 45, 8], ⟨678, true, (153269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 92, 50, 108, 37, 23, 19], ⟨689, true, (21299/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [77, 15, 50, 109, 42, 96, 30], ⟨468, true, (82063/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [76, 85, 47, 107, 10, 99, 98], ⟨347, true, (20367/100000)⟩⟩]
def state73 : List Endpoint := [⟨347, true, (20367/100000)⟩, ⟨468, true, (82063/500000)⟩, ⟨689, true, (21299/125000)⟩, ⟨678, true, (153269/1000000)⟩, ⟨158, true, (102853/250000)⟩, ⟨128, true, (352529/1000000)⟩, ⟨259, true, (182609/500000)⟩, ⟨123, true, (182237/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨347, true, (20367/100000)⟩, ⟨468, true, (82063/500000)⟩, ⟨689, true, (21299/125000)⟩, ⟨678, true, (153269/1000000)⟩, ⟨158, true, (102853/250000)⟩, ⟨128, true, (352529/1000000)⟩, ⟨259, true, (182609/500000)⟩, ⟨123, true, (182237/500000)⟩, ⟨18, true, (376521/1000000)⟩, ⟨59, true, (319309/1000000)⟩, ⟨39, true, (412463/1000000)⟩, ⟨257, true, (15339/125000)⟩, ⟨79, true, (133309/1000000)⟩, ⟨578, true, (132457/1000000)⟩, ⟨346, true, (149709/1000000)⟩, ⟨369, true, (135343/1000000)⟩, ⟨126, true, (144949/1000000)⟩, ⟨168, true, (5729/50000)⟩, ⟨356, true, (81677/500000)⟩, ⟨279, true, (74753/500000)⟩, ⟨129, true, (29159/250000)⟩, ⟨146, true, (108041/500000)⟩, ⟨138, true, (59511/500000)⟩, ⟨269, true, (145891/1000000)⟩, ⟨29, true, (4491/40000)⟩, ⟨489, true, (175833/500000)⟩, ⟨258, true, (95133/250000)⟩, ⟨15, true, (176249/500000)⟩, ⟨48, true, (35011/100000)⟩, ⟨13, true, (354941/1000000)⟩, ⟨249, true, (35413/50000)⟩, ⟨37, true, (75061/200000)⟩, ⟨16, true, (168941/1000000)⟩, ⟨456, true, (98233/500000)⟩, ⟨27, true, (4409/31250)⟩, ⟨589, false, (43279269247/63001000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (6309142571/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 30, 32, 36, 43, 44, 45, 46, 50, 53, 60, 61, 63, 64, 65, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [44, 51, 12, 72, 75, 66, 23], ⟨267, true, (25113/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [45, 52, 13, 73, 29, 58, 26], ⟨478, true, (82839/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [45, 19, 72, 34, 80, 9, 71], ⟨236, true, (126529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [44, 21, 69, 0, 79, 32, 30], ⟨16, true, (42239/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [45, 22, 70, 1, 38, 35, 76], ⟨67, true, (138299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [46, 23, 71, 2, 29, 15, 14], ⟨69, true, (184139/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [46, 66, 22, 3, 32, 67, 10], ⟨568, true, (608/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 67, 23, 4, 26, 66, 57], ⟨679, true, (50481/500000)⟩⟩]
def state74 : List Endpoint := [⟨679, true, (50481/500000)⟩, ⟨568, true, (608/3125)⟩, ⟨69, true, (184139/1000000)⟩, ⟨67, true, (138299/1000000)⟩, ⟨16, true, (42239/250000)⟩, ⟨236, true, (126529/1000000)⟩, ⟨478, true, (82839/500000)⟩, ⟨267, true, (25113/250000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [47, 41, 74, 75, 38, 14], ⟨269, true, (72947/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 30, 25, 76, 78, 72, 31], ⟨368, true, (95761/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [47, 59, 64, 8, 78, 15, 30], ⟨127, true, (200117/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [46, 60, 62, 24, 38, 19, 82], ⟨17, true, (166513/1000000)⟩⟩, ⟨.polynomial 63, [11, 4], ⟨249, true, (88533/125000)⟩⟩, ⟨.polynomial 64, [87, 9, 73], ⟨13, true, (88739/250000)⟩⟩, ⟨.polynomial 65, [87, 84, 15], ⟨48, true, (175063/500000)⟩⟩, ⟨.polynomial 66, [87, 3, 68], ⟨15, true, (352513/1000000)⟩⟩]
def state75 : List Endpoint := [⟨15, true, (352513/1000000)⟩, ⟨48, true, (175063/500000)⟩, ⟨13, true, (88739/250000)⟩, ⟨249, true, (88533/125000)⟩, ⟨17, true, (166513/1000000)⟩, ⟨127, true, (200117/1000000)⟩, ⟨368, true, (95761/1000000)⟩, ⟨269, true, (72947/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 68, [11, 86, 19], ⟨78, true, (48071/125000)⟩⟩, ⟨.polynomial 88, [87, 11, 19], ⟨89, true, (447531/1000000)⟩⟩, ⟨.polynomial 69, [15, 34, 78], ⟨123, true, (182239/500000)⟩⟩, ⟨.polynomial 70, [16, 10, 34], ⟨239, true, (203883/500000)⟩⟩, ⟨.polynomial 71, [31, 9, 73], ⟨125, true, (415829/1000000)⟩⟩, ⟨.polynomial 72, [87, 86, 14], ⟨258, true, (4757/12500)⟩⟩, ⟨.polynomial 75, [87, 13, 24], ⟨289, true, (204643/500000)⟩⟩, ⟨.polynomial 1, [23, 82, 77], ⟨349, true, (38967/100000)⟩⟩]
def state76 : List Endpoint := [⟨349, true, (38967/100000)⟩, ⟨289, true, (204643/500000)⟩, ⟨258, true, (4757/12500)⟩, ⟨125, true, (415829/1000000)⟩, ⟨239, true, (203883/500000)⟩, ⟨123, true, (182239/500000)⟩, ⟨89, true, (447531/1000000)⟩, ⟨78, true, (48071/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨349, true, (38967/100000)⟩, ⟨289, true, (204643/500000)⟩, ⟨258, true, (4757/12500)⟩, ⟨125, true, (415829/1000000)⟩, ⟨239, true, (203883/500000)⟩, ⟨123, true, (182239/500000)⟩, ⟨89, true, (447531/1000000)⟩, ⟨78, true, (48071/125000)⟩, ⟨15, true, (352513/1000000)⟩, ⟨48, true, (175063/500000)⟩, ⟨13, true, (88739/250000)⟩, ⟨249, true, (88533/125000)⟩, ⟨368, true, (95761/1000000)⟩, ⟨69, true, (184139/1000000)⟩, ⟨16, true, (42239/250000)⟩, ⟨236, true, (126529/1000000)⟩, ⟨478, true, (82839/500000)⟩, ⟨259, true, (182609/500000)⟩, ⟨346, true, (149709/1000000)⟩, ⟨129, true, (29159/250000)⟩, ⟨456, true, (98233/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52498789589/63001000000)⟩, ⟨39, false, (26065097919/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120530621/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 18, 20, 21, 22, 30, 38, 44, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 76, [16, 39, 34], ⟨489, true, (175839/500000)⟩⟩, ⟨.polynomial 2, [61, 20, 60, 12, 24], ⟨29, true, (28069/250000)⟩⟩, ⟨.polynomial 3, [53, 19, 13, 52, 26], ⟨269, true, (29179/200000)⟩⟩, ⟨.polynomial 5, [8, 50, 55, 51, 30], ⟨138, true, (7439/62500)⟩⟩, ⟨.polynomial 80, [56, 4, 8, 51, 31], ⟨389, true, (112367/1000000)⟩⟩, ⟨.polynomial 89, [59, 4, 11, 45, 35], ⟨189, true, (5909/31250)⟩⟩, ⟨.polynomial 16, [17, 40, 7, 45, 28], ⟨279, true, (18689/125000)⟩⟩, ⟨.polynomial 83, [52, 9, 19, 10, 3, 57, 33], ⟨168, true, (22917/200000)⟩⟩]
def state77 : List Endpoint := [⟨168, true, (22917/200000)⟩, ⟨279, true, (18689/125000)⟩, ⟨189, true, (5909/31250)⟩, ⟨389, true, (112367/1000000)⟩, ⟨138, true, (7439/62500)⟩, ⟨269, true, (29179/200000)⟩, ⟨29, true, (28069/250000)⟩, ⟨489, true, (175839/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 23, [54, 66, 16, 23, 18, 58, 41], ⟨126, true, (72477/500000)⟩⟩, ⟨.polynomial 29, [49, 24, 28, 27, 20, 54, 32], ⟨369, true, (135347/1000000)⟩⟩, ⟨.polynomial 91, [17, 47, 44, 18, 16, 48, 31], ⟨79, true, (133323/1000000)⟩⟩, ⟨.polynomial 33, [71, 47, 22, 66, 9, 54, 41], ⟨257, true, (122713/1000000)⟩⟩, ⟨.polynomial 90, [27, 3, 57], ⟨123, true, (364483/1000000)⟩⟩, ⟨.polynomial 52, [1, 6, 49], ⟨259, true, (14609/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [46, 59, 28, 71, 20, 9, 8], ⟨689, true, (85203/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [46, 5, 28, 72, 24, 62, 14], ⟨468, true, (41033/250000)⟩⟩]
def state78 : List Endpoint := [⟨468, true, (41033/250000)⟩, ⟨689, true, (85203/500000)⟩, ⟨259, true, (14609/40000)⟩, ⟨123, true, (364483/1000000)⟩, ⟨257, true, (122713/1000000)⟩, ⟨79, true, (133323/1000000)⟩, ⟨369, true, (135347/1000000)⟩, ⟨126, true, (72477/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨468, true, (41033/250000)⟩, ⟨689, true, (85203/500000)⟩, ⟨259, true, (14609/40000)⟩, ⟨123, true, (364483/1000000)⟩, ⟨79, true, (133323/1000000)⟩, ⟨126, true, (72477/500000)⟩, ⟨168, true, (22917/200000)⟩, ⟨279, true, (18689/125000)⟩, ⟨269, true, (29179/200000)⟩, ⟨489, true, (175839/500000)⟩, ⟨48, true, (175063/500000)⟩, ⟨249, true, (88533/125000)⟩, ⟨16, true, (42239/250000)⟩, ⟨456, true, (98233/500000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨245, false, (171755320012749/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 5, 7, 8, 9, 13, 15, 25, 27, 30, 36, 38, 40, 41, 44, 45, 50, 51, 52, 55, 56, 57, 58, 60, 61, 65, 66, 67, 68, 69, 71, 72, 74, 77] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [18, 21, 4, 33, 35, 29, 8], ⟨267, true, (100453/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [19, 22, 5, 34, 11, 26, 10], ⟨478, true, (82841/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [19, 8, 34, 14, 38, 5, 33], ⟨236, true, (12653/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [19, 30, 8, 0, 10, 29, 23], ⟨679, true, (100963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [19, 17, 33, 34, 15, 6], ⟨269, true, (18237/125000)⟩⟩, ⟨.polynomial 63, [4, 1], ⟨249, true, (354133/500000)⟩⟩, ⟨.polynomial 65, [40, 38, 6], ⟨48, true, (87533/250000)⟩⟩, ⟨.polynomial 75, [35, 2, 8], ⟨289, true, (204651/500000)⟩⟩]
def state79 : List Endpoint := [⟨289, true, (204651/500000)⟩, ⟨48, true, (87533/250000)⟩, ⟨249, true, (354133/500000)⟩, ⟨269, true, (18237/125000)⟩, ⟨679, true, (100963/1000000)⟩, ⟨236, true, (12653/100000)⟩, ⟨478, true, (82841/500000)⟩, ⟨267, true, (100453/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨289, true, (204651/500000)⟩, ⟨48, true, (87533/250000)⟩, ⟨249, true, (354133/500000)⟩, ⟨478, true, (82841/500000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 6, 22, 27, 30, 31, 32] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 76, [3, 6, 5], ⟨489, true, (175841/500000)⟩⟩, ⟨.polynomial 16, [3, 6, 1, 7, 5], ⟨279, true, (29903/200000)⟩⟩]
def state80 : List Endpoint := [⟨279, true, (29903/200000)⟩, ⟨489, true, (175841/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-87533/250000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-354133/500000),[])]
def factor2 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-175841/500000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-29903/200000),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (87533/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((87533/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (354133/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((354133/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (175841/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((175841/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (29903/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((29903/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(220939/500000)), ((545223/1000000),(220/251)), ((473637/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((13651/50000),(161721/250000)), ((586423/1000000),(220/251)), ((715409/1000000),1), ((31/251),(515359/1000000)), ((31/251),(47869/100000)), ((97731/125000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(473637/1000000)⟩, ⟨1,12,false,(47869/100000)⟩, ⟨2,11,false,(515359/1000000)⟩, ⟨3,13,true,(97731/125000)⟩, ⟨4,8,true,(13651/50000)⟩, ⟨5,9,true,(586423/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  exact coordinate_bounds p hbox hs hstate80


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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmppmmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmmpmpmm
